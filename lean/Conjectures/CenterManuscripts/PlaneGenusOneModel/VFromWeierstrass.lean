import Mathlib
import Conjectures.CenterManuscripts.PlaneCubicPunctures
import Conjectures.CenterManuscripts.PlaneGenusOneModel.VCore
import Conjectures.CenterManuscripts.PlaneGenusOneModel.VPGL3
import Conjectures.CenterManuscripts.PlaneGenusOneModel.VToWeierstrass

/- SPDX-License-Identifier: Apache-2.0
Adapted from CGandGameEngineLearner/goldbach-proofs (lean/Conjectures/CenterManuscripts/ModelPaddedExistence/FromWeierstrass.lean) at d712b11971
with namespace renamed to avoid duplicate declaration collision with ModelMarkedDegrees. -/

noncomputable section

namespace Conjectures.CenterManuscripts.MpeFromWV1

open Conjectures.CenterManuscripts.MpeCoreV1
open Conjectures.CenterManuscripts.MpePGL3V1
open Conjectures.CenterManuscripts.MpeToWV1

-- Helper: if y0 = 0 on y^2 = x^3 + a x + b with 4 a^3 + 27 b^2 != 0, then 3 x0^2 + a != 0.

lemma three_sq_add_ne_zero {a b x0 : ℚ} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hroot : x0 ^ 3 + a * x0 + b = 0) : 3 * x0 ^ 2 + a ≠ 0 := by
  intro h0
  apply hdisc
  have ha : a = -(3 * x0 ^ 2) := by linarith
  have hb : b = 2 * x0 ^ 3 := by linear_combination hroot - x0 * h0
  rw [ha, hb]
  ring

-- Section 1: m = 2 smooth cubic from E and one rational point P1 = (x1, y1) in Z E.

lemma weierstrass_to_cubic_m2 {E : L} {ce a b x1 y1 : ℚ}
    (hce : 0 < ce) (hE_one : one E) (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hrat_E : rat E = MvPolynomial.C ce *
      (MvPolynomial.X 1 ^ 2 - (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 +
        MvPolynomial.C b)))
    (hP1 : (x1, y1) ∈ Z E) :
    ∃ (w0 : L) (p q : M),
      one w0 ∧ (poly w0).totalDegree = 3 ∧ iso E w0 p q ∧
      (X E p).ncard = (X w0 q).ncard + 1 := by
  classical
  have hP1_eq : y1 ^ 2 = x1 ^ 3 + a * x1 + b := by
    have h0 : evQ E (x1, y1) = 0 := hP1
    rw [evQ_of_rat_mul hrat_E, mul_eq_zero, or_iff_right hce.ne'] at h0
    simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    linarith
  let fW : QP := (MvPolynomial.X 0 - MvPolynomial.C x1) * MvPolynomial.X 1 ^ 2 -
    MvPolynomial.C (2 * y1) * MvPolynomial.X 1 -
    (MvPolynomial.X 0 ^ 2 + MvPolynomial.C x1 * MvPolynomial.X 0 + MvPolynomial.C (x1 ^ 2 + a))
  obtain ⟨w0, cw, hcw_pos, hrat_w0, hdeg_w0⟩ := integral_rep fW
  have hceK : algebraMap ℚ K ce ≠ 0 := (map_ne_zero _).mpr hce.ne'
  have hcwK : algebraMap ℚ K cw ≠ 0 := (map_ne_zero _).mpr hcw_pos.ne'
  have hfW_deg : fW.totalDegree = 3 := by
    have hle : fW.totalDegree ≤ 3 := by
      unfold fW
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have h1 : (MvPolynomial.X 0 - MvPolynomial.C x1 : QP).totalDegree ≤ 1 :=
            (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
          have h2 : ((MvPolynomial.X 1 : QP) ^ 2).totalDegree ≤ 2 := by
            rw [pow_two]; exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
          omega
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]; omega)
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · rw [pow_two]; exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_X]; omega)
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]; omega)
    have hcoeff : fW.coeff (Finsupp.single 0 1 + Finsupp.single 1 2) = 1 := by
      have hexp : fW = MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 -
          MvPolynomial.C x1 * MvPolynomial.X 1 ^ 2 -
          MvPolynomial.C (2 * y1) * MvPolynomial.X 1 -
          MvPolynomial.X 0 ^ 2 - MvPolynomial.C x1 * MvPolynomial.X 0 -
          MvPolynomial.C (x1 ^ 2 + a) := by dsimp [fW]; ring
      rw [hexp]
      have hm : ∀ (r : ℚ) (i j : ℕ),
          (MvPolynomial.C r * (MvPolynomial.X 0 : QP) ^ i * MvPolynomial.X 1 ^ j).coeff
            (Finsupp.single 0 1 + Finsupp.single 1 2) =
          if i = 1 ∧ j = 2 then r else 0 := by
        intro r i j
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one,
          MvPolynomial.coeff_monomial]
        by_cases h : i = 1 ∧ j = 2
        · rw [h.1, h.2]; simp
        · have hne : Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j ≠
              Finsupp.single 0 1 + Finsupp.single 1 2 := by
            intro heq
            have h0 := DFunLike.congr_fun heq 0
            have h1 := DFunLike.congr_fun heq 1
            simp at h0 h1
            exact h ⟨h0, h1⟩
          rw [if_neg hne, if_neg h]
      have h12 : ((MvPolynomial.X 0 : QP) * MvPolynomial.X 1 ^ 2).coeff
          (Finsupp.single 0 1 + Finsupp.single 1 2) = 1 := by
        simpa using hm 1 1 2
      have h02 : (MvPolynomial.C x1 * (MvPolynomial.X 1 : QP) ^ 2).coeff
          (Finsupp.single 0 1 + Finsupp.single 1 2) = 0 := by
        simpa using hm x1 0 2
      have h01 : (MvPolynomial.C (2 * y1) * (MvPolynomial.X 1 : QP)).coeff
          (Finsupp.single 0 1 + Finsupp.single 1 2) = 0 := by
        simpa using hm (2 * y1) 0 1
      have h20 : ((MvPolynomial.X 0 : QP) ^ 2).coeff
          (Finsupp.single 0 1 + Finsupp.single 1 2) = 0 := by
        simpa using hm 1 2 0
      have h10 : (MvPolynomial.C x1 * (MvPolynomial.X 0 : QP)).coeff
          (Finsupp.single 0 1 + Finsupp.single 1 2) = 0 := by
        simpa using hm x1 1 0
      have h00 : (MvPolynomial.C (x1 ^ 2 + a) : QP).coeff
          (Finsupp.single 0 1 + Finsupp.single 1 2) = 0 := by
        have := hm (x1 ^ 2 + a) 0 0
        simpa only [pow_zero, mul_one, OfNat.zero_ne_ofNat, zero_ne_one, false_and, ↓reduceIte] using this
      simp only [MvPolynomial.coeff_sub, h12, h02, h01, h20, h10, h00, sub_zero]
    have hge : 3 ≤ fW.totalDegree := by
      have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero))
      rw [fin2_finsupp_sum] at this
      simpa using this
    omega
  have hw0_deg : (poly w0).totalDegree = 3 := by rw [hdeg_w0, hfW_deg]
  -- Prove absq w0 via quadratic in v over K[u].
  have hw0_absq : absq w0 := by
    change Irreducible (extK w0)
    rw [extK_of_rat_mul hrat_w0]
    let A0 : Polynomial K := Polynomial.X - Polynomial.C (algebraMap ℚ K x1)
    let B0 : Polynomial K := Polynomial.C (-algebraMap ℚ K (2 * y1))
    let C0 : Polynomial K := -(Polynomial.X ^ 2 + Polynomial.C (algebraMap ℚ K x1) * Polynomial.X +
      Polynomial.C (algebraMap ℚ K (x1 ^ 2 + a)))
    let P : Polynomial (Polynomial K) :=
      Polynomial.C A0 * Polynomial.X ^ 2 + Polynomial.C B0 * Polynomial.X + Polynomial.C C0
    have hmap : MvPolynomial.map (algebraMap ℚ K) fW = bvK P := by
      simp only [P, A0, B0, C0, fW, map_sub, map_add, map_mul, map_pow, map_neg,
        MvPolynomial.map_C, MvPolynomial.map_X,
        Polynomial.Bivariate.equivMvPolynomial_X,
        Polynomial.Bivariate.equivMvPolynomial_C_X,
        Polynomial.Bivariate.equivMvPolynomial_C_C]
      ring
    rw [hmap]
    suffices hP : Irreducible P by
      exact (associated_unit_mul_left _ _
        ((isUnit_iff_ne_zero.mpr hcwK).map MvPolynomial.C)).irreducible_iff.mpr (hP.map bvK.toMulEquiv)
    have hA0_ne : A0 ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hP_prim : P.IsPrimitive := by
      rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
      intro r hr
      rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
      have hr2 : r ∣ A0 := by simpa [P, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hr 2
      have hr1 : r ∣ B0 := by simpa [P, Polynomial.coeff_C_mul, Polynomial.coeff_X] using hr 1
      have hr0 : r ∣ C0 := by simpa [P, Polynomial.coeff_C_mul, Polynomial.coeff_X] using hr 0
      rcases hr2 with ⟨s, hs⟩
      rcases (Polynomial.irreducible_X_sub_C (algebraMap ℚ K x1)).isUnit_or_isUnit hs with hu | hu
      · exact hu
      · exfalso
        have hdvd_lin : A0 ∣ r := by
          rcases hu with ⟨u, rfl⟩
          exact ⟨↑u⁻¹, by rw [hs, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]⟩
        have hB_root : B0.eval (algebraMap ℚ K x1) = 0 :=
          Polynomial.dvd_iff_isRoot.mp (dvd_trans hdvd_lin hr1)
        have hC_root : C0.eval (algebraMap ℚ K x1) = 0 :=
          Polynomial.dvd_iff_isRoot.mp (dvd_trans hdvd_lin hr0)
        have hy1_0 : y1 = 0 := by
          simp only [B0, Polynomial.eval_C, neg_eq_zero, map_mul, map_ofNat] at hB_root
          have := (mul_eq_zero.mp hB_root).resolve_left two_ne_zero
          exact (map_eq_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mp this
        have h3_0 : 3 * x1 ^ 2 + a = 0 := by
          simp only [C0, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_pow,
            Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, neg_eq_zero] at hC_root
          have : algebraMap ℚ K (3 * x1 ^ 2 + a) = 0 := by
            simp only [map_add, map_mul, map_pow, map_ofNat] at hC_root ⊢
            linear_combination hC_root
          exact (map_eq_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mp this
        rw [hy1_0, zero_pow two_ne_zero] at hP1_eq
        exact three_sq_add_ne_zero hdisc hP1_eq.symm h3_0
    let iK := algebraMap (Polynomial K) (RatFunc K)
    have hiK_inj : Function.Injective iK := IsFractionRing.injective (Polynomial K) (RatFunc K)
    apply (hP_prim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).mpr
    have hPmap_eq : P.map iK = Polynomial.C (iK A0) * Polynomial.X ^ 2 +
        Polynomial.C (iK B0) * Polynomial.X + Polynomial.C (iK C0) := by
      simp [P]
    have hPmap_deg : (P.map iK).natDegree = 2 := by
      rw [hPmap_eq]
      exact Polynomial.natDegree_quadratic ((map_ne_zero_iff iK hiK_inj).mpr hA0_ne)
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hPmap_deg]; decide)
    intro v hv
    rw [Polynomial.IsRoot, hPmap_eq] at hv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X] at hv
    have hsq_rf : (2 * iK A0 * v + iK B0) ^ 2 = iK (B0 ^ 2 - 4 * A0 * C0) := by
      simp only [map_sub, map_pow, map_mul, map_ofNat]
      linear_combination 4 * iK A0 * hv
    have hdisc_poly : B0 ^ 2 - 4 * A0 * C0 = 4 * (Polynomial.X ^ 3 +
        Polynomial.C (algebraMap ℚ K a) * Polynomial.X + Polynomial.C (algebraMap ℚ K b)) := by
      have hP1K : (algebraMap ℚ K y1) ^ 2 = (algebraMap ℚ K x1) ^ 3 +
          algebraMap ℚ K a * algebraMap ℚ K x1 + algebraMap ℚ K b := by
        have := congrArg (algebraMap ℚ K) hP1_eq
        simpa using this
      dsimp only [A0, B0, C0]
      have hb_eq : Polynomial.C (algebraMap ℚ K b) = Polynomial.C ((algebraMap ℚ K y1) ^ 2 -
          (algebraMap ℚ K x1) ^ 3 - algebraMap ℚ K a * algebraMap ℚ K x1) := by
        congr 1; linear_combination -hP1K
      rw [hb_eq]
      simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat]
      ring
    rcases IsLocalization.surj (nonZeroDivisors (Polynomial K)) (2 * iK A0 * v + iK B0) with ⟨⟨num, den⟩, hden⟩
    have hden_ne : (den : Polynomial K) ≠ 0 := nonZeroDivisors.ne_zero den.2
    have hnum_eq : iK (num ^ 2) = iK (den ^ 2 * (B0 ^ 2 - 4 * A0 * C0)) := by
      have hden' : (2 * iK A0 * v + iK B0) * iK den = iK num := hden
      simp only [map_pow, map_mul]
      calc
        iK num ^ 2 = ((2 * iK A0 * v + iK B0) * iK den) ^ 2 := by rw [← hden']
        _ = iK den ^ 2 * (2 * iK A0 * v + iK B0) ^ 2 := by ring
        _ = iK den ^ 2 * iK (B0 ^ 2 - 4 * A0 * C0) := by rw [hsq_rf]
    have hpoly_sq : num ^ 2 = (den : Polynomial K) ^ 2 * (B0 ^ 2 - 4 * A0 * C0) :=
      hiK_inj hnum_eq
    have hcub_deg : (B0 ^ 2 - 4 * A0 * C0).natDegree = 3 := by
      rw [hdisc_poly]
      have h4 : (4 : Polynomial K) = Polynomial.C 4 := (map_ofNat Polynomial.C 4).symm
      rw [h4, Polynomial.natDegree_C_mul (by norm_num)]
      have h1 : Polynomial.X ^ 3 + Polynomial.C (algebraMap ℚ K a) * Polynomial.X +
          Polynomial.C (algebraMap ℚ K b) =
          Polynomial.C (1 : K) * Polynomial.X ^ 3 + Polynomial.C (0 : K) * Polynomial.X ^ 2 +
          Polynomial.C (algebraMap ℚ K a) * Polynomial.X + Polynomial.C (algebraMap ℚ K b) := by
        simp
      rw [h1]
      exact Polynomial.natDegree_cubic one_ne_zero
    have hcub_ne : B0 ^ 2 - 4 * A0 * C0 ≠ 0 := fun h0 => by
      rw [h0, Polynomial.natDegree_zero] at hcub_deg; omega
    have hdeg_eq := congrArg Polynomial.natDegree hpoly_sq
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul (pow_ne_zero 2 hden_ne) hcub_ne,
      Polynomial.natDegree_pow, hcub_deg] at hdeg_eq
    omega
  -- Rational maps p : E -> w0 (u = x, v = (y + y1)/(x - x1)) and q : w0 -> E (x = u, y = v*(u-x1) - y1).
  let dx : QP := MvPolynomial.X 0 - MvPolynomial.C x1
  obtain ⟨Np, p, hNp, hp0, hp1, hp2⟩ := mkMap_of_QP dx (MvPolynomial.X 0 * dx) (MvPolynomial.X 1 + MvPolynomial.C y1)
  obtain ⟨Nq, q, hNq, hq0, hq1, hq2⟩ := mkMap_of_QP dx (MvPolynomial.X 0 * dx)
    ((MvPolynomial.X 1 * dx - MvPolynomial.C y1) * dx)
  have hNpK : algebraMap ℚ K Np ≠ 0 := (map_ne_zero _).mpr hNp.ne'
  have hNqK : algebraMap ℚ K Nq ≠ 0 := (map_ne_zero _).mpr hNq.ne'
  have hP1K : (algebraMap ℚ K y1) ^ 2 = (algebraMap ℚ K x1) ^ 3 +
      algebraMap ℚ K a * algebraMap ℚ K x1 + algebraMap ℚ K b := by
    have := congrArg (algebraMap ℚ K) hP1_eq; simpa using this
  have hp1_iff : ∀ u : K × K, ev p.1 u = 0 ↔ u.1 - algebraMap ℚ K x1 = 0 := by
    intro u; rw [ev_of_rat_mul hp0, mul_eq_zero, or_iff_right hNpK]; simp [dx]
  have hq1_iff : ∀ v : K × K, ev q.1 v = 0 ↔ v.1 - algebraMap ℚ K x1 = 0 := by
    intro v; rw [ev_of_rat_mul hq0, mul_eq_zero, or_iff_right hNqK]; simp [dx]
  have hact_p : ∀ u : K × K, u.1 - algebraMap ℚ K x1 ≠ 0 →
      act p u = (u.1, (u.2 + algebraMap ℚ K y1) / (u.1 - algebraMap ℚ K x1)) := by
    intro u hu
    unfold act
    rw [ev_of_rat_mul hp0, ev_of_rat_mul hp1, ev_of_rat_mul hp2]
    simp only [dx, map_sub, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ext <;> dsimp only <;> field_simp [hNpK, hu]
  have hact_q : ∀ v : K × K, v.1 - algebraMap ℚ K x1 ≠ 0 →
      act q v = (v.1, v.2 * (v.1 - algebraMap ℚ K x1) - algebraMap ℚ K y1) := by
    intro v hv
    unfold act
    rw [ev_of_rat_mul hq0, ev_of_rat_mul hq1, ev_of_rat_mul hq2]
    simp only [dx, map_sub, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ext <;> dsimp only <;> field_simp [hNqK, hv]
  have hlr : ∀ u ∈ U E p, act p u ∈ U w0 q ∧ act q (act p u) = u := by
    intro u ⟨hu0, hup1⟩
    have hdx : u.1 - algebraMap ℚ K x1 ≠ 0 := fun h => hup1 ((hp1_iff u).mpr h)
    have hE0 : u.2 ^ 2 - (u.1 ^ 3 + algebraMap ℚ K a * u.1 + algebraMap ℚ K b) = 0 := by
      rw [ev_of_rat_mul hrat_E] at hu0
      have := (mul_eq_zero.mp hu0).resolve_left hceK
      simpa using this
    rw [hact_p u hdx]
    let v := (u.2 + algebraMap ℚ K y1) / (u.1 - algebraMap ℚ K x1)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [ev_of_rat_mul hrat_w0]
      simp only [fW, map_sub, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hmul : (u.1 - algebraMap ℚ K x1) *
          ((u.1 - algebraMap ℚ K x1) * v ^ 2 - 2 * algebraMap ℚ K y1 * v -
            (u.1 ^ 2 + algebraMap ℚ K x1 * u.1 + (algebraMap ℚ K x1 ^ 2 + algebraMap ℚ K a))) = 0 := by
        dsimp only [v]
        field_simp [hdx]
        linear_combination hE0 - hP1K
      rw [(mul_eq_zero.mp hmul).resolve_left hdx, mul_zero]
    · rw [ne_eq, hq1_iff]; exact hdx
    · rw [hact_q (u.1, v) hdx]
      ext
      · rfl
      · dsimp only [v]; field_simp [hdx]; ring
  have hrl : ∀ v ∈ U w0 q, act q v ∈ U E p ∧ act p (act q v) = v := by
    intro v ⟨hv0, hvq1⟩
    have hdx : v.1 - algebraMap ℚ K x1 ≠ 0 := fun h => hvq1 ((hq1_iff v).mpr h)
    have hw0_0 : (v.1 - algebraMap ℚ K x1) * v.2 ^ 2 - 2 * algebraMap ℚ K y1 * v.2 -
        (v.1 ^ 2 + algebraMap ℚ K x1 * v.1 + (algebraMap ℚ K x1 ^ 2 + algebraMap ℚ K a)) = 0 := by
      rw [ev_of_rat_mul hrat_w0] at hv0
      have := (mul_eq_zero.mp hv0).resolve_left hcwK
      simpa [fW] using this
    rw [hact_q v hdx]
    let y := v.2 * (v.1 - algebraMap ℚ K x1) - algebraMap ℚ K y1
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [ev_of_rat_mul hrat_E]
      simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hE0 : y ^ 2 - (v.1 ^ 3 + algebraMap ℚ K a * v.1 + algebraMap ℚ K b) = 0 := by
        dsimp only [y]
        linear_combination (v.1 - algebraMap ℚ K x1) * hw0_0 + hP1K
      rw [hE0, mul_zero]
    · rw [ne_eq, hp1_iff]; exact hdx
    · rw [hact_p (v.1, y) hdx]
      ext
      · rfl
      · dsimp only [y]; field_simp [hdx]; ring
  have hUE_nonempty : (U E p).Nonempty := by
    have hnd : ¬ extK E ∣ extK p.1 := by
      intro hdvd
      have hdeg_p1 : (extK p.1).totalDegree ≤ 1 := by
        rw [extK_of_rat_mul hp0]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        simp only [dx, map_sub, MvPolynomial.map_X, MvPolynomial.map_C]
        exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
      have hp1_ne : extK p.1 ≠ 0 := by
        intro h0
        have := congrArg (MvPolynomial.eval ![algebraMap ℚ K x1 + 1, 0]) h0
        rw [extK_of_rat_mul hp0] at this
        simp only [dx, map_mul, map_sub, MvPolynomial.map_C, MvPolynomial.map_X,
          MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, add_sub_cancel_left,
          map_zero, mul_one] at this
        exact hNpK this
      have hE_deg : (extK E).totalDegree = 3 := by
        let fE0 : QP := MvPolynomial.X 1 ^ 2 - (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 +
          MvPolynomial.C b)
        have hcoeff : (MvPolynomial.map (algebraMap ℚ K) fE0).coeff (Finsupp.single 0 3) = -1 := by
          rw [MvPolynomial.coeff_map]
          have hq : fE0.coeff (Finsupp.single 0 3) = -1 := by
            have hne1 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 3 := by
              intro h; have := DFunLike.congr_fun h 0; simp at this
            have hne2 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 0 3 := by
              intro h; have := DFunLike.congr_fun h 0; simp at this
            have hne3 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 3 := by
              intro h; have := DFunLike.congr_fun h 0; simp at this
            simp only [fE0, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
              MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
              MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne1, hne2, hne3, ↓reduceIte,
              mul_zero, add_zero, zero_sub]
          rw [hq, map_neg, map_one]
        have hf_ne : MvPolynomial.map (algebraMap ℚ K) fE0 ≠ 0 := by
          intro h0
          have := congrArg (fun p : R => p.coeff (Finsupp.single 0 3)) h0
          rw [hcoeff, AddMonoidAlgebra.coeff_zero] at this
          norm_num at this
        have hrat_E' : rat E = MvPolynomial.C ce * fE0 := hrat_E
        rw [extK_of_rat_mul hrat_E',
          MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.C_ne_zero.mpr hceK) hf_ne,
          MvPolynomial.totalDegree_C, zero_add]
        have hge : 3 ≤ (MvPolynomial.map (algebraMap ℚ K) fE0).totalDegree := by
          have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; norm_num))
          rw [fin2_finsupp_sum] at this; simpa using this
        have hle : (MvPolynomial.map (algebraMap ℚ K) fE0).totalDegree ≤ 3 := by
          simp only [fE0, map_sub, map_add, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X]
          refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
          · rw [pow_two]; exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_X]; omega)
          · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
            refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
            · rw [pow_succ, pow_two]
              refine (MvPolynomial.totalDegree_mul _ _).trans ?_
              have h2 : ((MvPolynomial.X 0 : R) * MvPolynomial.X 0).totalDegree ≤ 2 :=
                (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_X])
              rw [MvPolynomial.totalDegree_X]; omega
            · exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]; omega)
        omega
      rcases hdvd with ⟨r, hr⟩
      have hr_ne : r ≠ 0 := fun h0 => hp1_ne (by rw [hr, h0, mul_zero])
      have hE_ne : extK E ≠ 0 := hE_one.1.ne_zero
      have h3 : 3 ≤ (extK p.1).totalDegree := by
        rw [hr, MvPolynomial.totalDegree_mul_of_isDomain hE_ne hr_ne, hE_deg]; omega
      omega
    obtain ⟨u0, v0, ha, hb⟩ := exists_K_point_avoiding hE_one.1 hnd
    exact ⟨(u0, v0), by rwa [ev_eq_eval_extK], by rwa [ev_eq_eval_extK]⟩
  have hUw0_nonempty : (U w0 q).Nonempty := by
    rcases hUE_nonempty with ⟨u, hu⟩
    exact ⟨act p u, (hlr u hu).1⟩
  have hiso : iso E w0 p q := ⟨hUE_nonempty, hUw0_nonempty, hlr, hrl⟩
  have hw0_one : one w0 := iso_preserves_one hE_one hw0_absq hiso
  refine ⟨w0, p, q, hw0_one, hw0_deg, hiso, ?_⟩
  -- Compute |X E p| and |X w0 q|: always |X E p| = |X w0 q| + 1.
  have hXp_iff : ∀ u : ℚ × ℚ, u ∈ X E p ↔ u.1 = x1 ∧ (u.2 = y1 ∨ u.2 = -y1) := by
    intro ⟨x, y⟩
    simp only [X, Z, Set.mem_inter_iff, Set.mem_ofPred_eq]
    change (evQ E (x, y) = 0 ∧ evQ p.1 (x, y) = 0) ↔ _
    rw [evQ_of_rat_mul hrat_E, evQ_of_rat_mul hp0, mul_eq_zero, or_iff_right hce.ne',
      mul_eq_zero, or_iff_right hNp.ne']
    simp only [dx, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_zero]
    constructor
    · rintro ⟨h1, rfl⟩
      refine ⟨rfl, ?_⟩
      have hsq : y ^ 2 = y1 ^ 2 := by linarith [hP1_eq]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    · rintro ⟨rfl, rfl | rfl⟩
      · exact ⟨by linarith [hP1_eq], rfl⟩
      · exact ⟨by linear_combination hP1_eq, rfl⟩
  have hXq_iff : ∀ v : ℚ × ℚ, v ∈ X w0 q ↔ v.1 = x1 ∧ 2 * y1 * v.2 + (3 * x1 ^ 2 + a) = 0 := by
    intro ⟨u, v⟩
    simp only [X, Z, Set.mem_inter_iff, Set.mem_ofPred_eq]
    change (evQ w0 (u, v) = 0 ∧ evQ q.1 (u, v) = 0) ↔ _
    rw [evQ_of_rat_mul hrat_w0, evQ_of_rat_mul hq0, mul_eq_zero, or_iff_right hcw_pos.ne',
      mul_eq_zero, or_iff_right hNq.ne']
    simp only [fW, dx, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_zero]
    constructor
    · rintro ⟨h1, rfl⟩; refine ⟨rfl, ?_⟩; linear_combination -h1
    · rintro ⟨rfl, h2⟩; refine ⟨?_, rfl⟩; linear_combination -h2
  by_cases hy1 : y1 = 0
  · have h3_ne : 3 * x1 ^ 2 + a ≠ 0 := by
      rw [hy1, zero_pow two_ne_zero] at hP1_eq
      exact three_sq_add_ne_zero hdisc hP1_eq.symm
    have hXp_eq : X E p = {(x1, 0)} := by
      ext ⟨x, y⟩; rw [hXp_iff]; simp [hy1]
    have hXq_eq : X w0 q = ∅ := by
      ext ⟨u, v⟩; rw [hXq_iff]; simp [hy1, h3_ne]
    rw [hXp_eq, hXq_eq, Set.ncard_singleton, Set.ncard_empty]
  · have hXp_eq : X E p = {(x1, y1), (x1, -y1)} := by
      ext ⟨x, y⟩; rw [hXp_iff]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; tauto
    have hne : (x1, y1) ≠ (x1, -y1) := by intro h; have := congrArg Prod.snd h; exact hy1 (by linarith)
    let v0 : ℚ := -(3 * x1 ^ 2 + a) / (2 * y1)
    have hXq_eq : X w0 q = {(x1, v0)} := by
      ext ⟨u, v⟩; rw [hXq_iff]
      simp only [Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, hlin⟩
        refine ⟨rfl, ?_⟩; dsimp [v0]; field_simp [hy1]; linarith
      · rintro ⟨rfl, rfl⟩
        refine ⟨rfl, ?_⟩; dsimp [v0]; field_simp [hy1]; ring
    rw [hXp_eq, hXq_eq, Set.ncard_pair hne, Set.ncard_singleton]

-- Section 2: m = 3 smooth cubic from E and two distinct rational points P1 != P2 in Z E.

private lemma subcase3b_absq {a b x1 y1 x2 y2 : ℚ}
    (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hP1_eq : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (hP2_eq : y2 ^ 2 = x2 ^ 3 + a * x2 + b)
    (hx_eq : x1 ≠ x2) :
    let d : ℚ := x1 - x2
    let fW : QP := -MvPolynomial.C d * MvPolynomial.X 0 * MvPolynomial.X 1 *
        (MvPolynomial.X 0 - MvPolynomial.X 1) +
      MvPolynomial.C (y1 + y2) * (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2 +
      MvPolynomial.C d * (MvPolynomial.C (2 * x1 + x2) * MvPolynomial.X 0 -
        MvPolynomial.C (x1 + 2 * x2) * MvPolynomial.X 1 + MvPolynomial.C (y1 - y2))
    fW.totalDegree = 3 ∧ Irreducible (MvPolynomial.map (algebraMap ℚ K) fW) := by
  classical
  intro d fW
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hx_eq
  have hdK : algebraMap ℚ K d ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hd_ne
  have hfW_deg : fW.totalDegree = 3 := by
    have hle : fW.totalDegree ≤ 3 := by
      dsimp only [fW]
      have hlin : (MvPolynomial.X 0 - MvPolynomial.X 1 : QP).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have h2 : (-MvPolynomial.C d * MvPolynomial.X 0 : QP).totalDegree ≤ 1 := by
            rw [← map_neg]
            exact (MvPolynomial.totalDegree_mul _ _).trans
              (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
          have h3 : (-MvPolynomial.C d * MvPolynomial.X 0 * MvPolynomial.X 1 : QP).totalDegree ≤ 2 :=
            (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_X]; omega)
          omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add, pow_two]
          exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]; omega)
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]; omega)
    have hcoeff : fW.coeff (Finsupp.single 0 2 + Finsupp.single 1 1) = -d := by
      have hexp : fW = MvPolynomial.C (-d) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
          MvPolynomial.C d * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
          MvPolynomial.C (y1 + y2) * MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C (-2 * (y1 + y2)) * MvPolynomial.X 0 * MvPolynomial.X 1 +
          MvPolynomial.C (y1 + y2) * MvPolynomial.X 1 ^ 2 +
          MvPolynomial.C (d * (2 * x1 + x2)) * MvPolynomial.X 0 +
          MvPolynomial.C (-d * (x1 + 2 * x2)) * MvPolynomial.X 1 +
          MvPolynomial.C (d * (y1 - y2)) := by
        dsimp [fW]; simp only [map_neg, map_mul, map_add, map_sub, map_ofNat]; ring
      rw [hexp]
      have hm : ∀ (r : ℚ) (i j : ℕ),
          (MvPolynomial.C r * (MvPolynomial.X 0 : QP) ^ i * MvPolynomial.X 1 ^ j).coeff
            (Finsupp.single 0 2 + Finsupp.single 1 1) =
          if i = 2 ∧ j = 1 then r else 0 := by
        intro r i j
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one,
          MvPolynomial.coeff_monomial]
        by_cases h : i = 2 ∧ j = 1
        · rw [h.1, h.2]; simp
        · have hne : Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j ≠
              Finsupp.single 0 2 + Finsupp.single 1 1 := by
            intro heq
            have h0 := DFunLike.congr_fun heq 0
            have h1 := DFunLike.congr_fun heq 1
            simp at h0 h1
            exact h ⟨h0, h1⟩
          rw [if_neg hne, if_neg h]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      have h21 := hm (-d) 2 1
      have h12 := hm d 1 2
      have h20 := hm (y1 + y2) 2 0
      have h11 := hm (-2 * (y1 + y2)) 1 1
      have h02 := hm (y1 + y2) 0 2
      have h10 := hm (d * (2 * x1 + x2)) 1 0
      have h01 := hm (-d * (x1 + 2 * x2)) 0 1
      have h00 := hm (d * (y1 - y2)) 0 0
      simp only [pow_one, pow_zero, mul_one, and_self, ↓reduceIte, OfNat.one_ne_ofNat,
        and_false, false_and, OfNat.zero_ne_ofNat, zero_ne_one] at h21 h12 h20 h11 h02 h10 h01 h00
      rw [h21, h12, h20, h11, h02, h10, h01, h00]
      ring
    have hge : 3 ≤ fW.totalDegree := by
      have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr
        (by rw [hcoeff]; exact neg_ne_zero.mpr hd_ne))
      rw [fin2_finsupp_sum] at this; simpa using this
    omega
  refine ⟨hfW_deg, ?_⟩
  let WK : R := MvPolynomial.map (algebraMap ℚ K) fW
  have hWK_deg : WK.totalDegree = 3 := by
    have hsupp : WK.support = fW.support := by
      ext m; simp [WK, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map,
        map_eq_zero_iff _ (algebraMap ℚ K).injective]
    unfold MvPolynomial.totalDegree; rw [hsupp]; exact hfW_deg
  have hWK_ne : WK ≠ 0 := fun h0 => by rw [h0, MvPolynomial.totalDegree_zero] at hWK_deg; omega
  have hno_lin : ∀ (α β γ : K), (α ≠ 0 ∨ β ≠ 0) →
      ¬ (MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1 + MvPolynomial.C γ) ∣ WK := by
    intro α β γ hab ⟨Q, hQ⟩
    have hW3 : MvPolynomial.homogeneousComponent 3 WK =
        MvPolynomial.C (-algebraMap ℚ K d) * MvPolynomial.X 0 * MvPolynomial.X 1 *
          (MvPolynomial.X 0 - MvPolynomial.X 1) := by
      have hexp : WK = MvPolynomial.C (-algebraMap ℚ K d) * MvPolynomial.X 0 * MvPolynomial.X 1 *
          (MvPolynomial.X 0 - MvPolynomial.X 1) +
          (MvPolynomial.C (algebraMap ℚ K (y1 + y2)) * (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2 +
          MvPolynomial.C (algebraMap ℚ K d) *
            (MvPolynomial.C (algebraMap ℚ K (2 * x1 + x2)) * MvPolynomial.X 0 -
              MvPolynomial.C (algebraMap ℚ K (x1 + 2 * x2)) * MvPolynomial.X 1 +
              MvPolynomial.C (algebraMap ℚ K (y1 - y2)))) := by
        simp only [WK, fW, map_add, map_sub, map_mul, map_pow, map_neg, MvPolynomial.map_C,
          MvPolynomial.map_X]
        ring
      rw [hexp, map_add]
      have h3 : (MvPolynomial.C (-algebraMap ℚ K d) * MvPolynomial.X 0 * MvPolynomial.X 1 *
          (MvPolynomial.X 0 - MvPolynomial.X 1) : R).IsHomogeneous 3 := by
        have hX := fun i : Fin 2 => MvPolynomial.isHomogeneous_X K i
        have hC := MvPolynomial.isHomogeneous_C (Fin 2) (-algebraMap ℚ K d)
        have h1 := ((hC.mul (hX 0)).mul (hX 1)).mul ((hX 0).sub (hX 1))
        simpa using h1
      have hlow : (MvPolynomial.C (algebraMap ℚ K (y1 + y2)) * (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2 +
          MvPolynomial.C (algebraMap ℚ K d) *
            (MvPolynomial.C (algebraMap ℚ K (2 * x1 + x2)) * MvPolynomial.X 0 -
              MvPolynomial.C (algebraMap ℚ K (x1 + 2 * x2)) * MvPolynomial.X 1 +
              MvPolynomial.C (algebraMap ℚ K (y1 - y2))) : R).totalDegree ≤ 2 := by
        have hlin : (MvPolynomial.X 0 - MvPolynomial.X 1 : R).totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add, pow_two]
          exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
          refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
          · exact (MvPolynomial.totalDegree_mul _ _).trans
              (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]; omega)
          · exact (MvPolynomial.totalDegree_mul _ _).trans
              (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]; omega)
      rw [MvPolynomial.homogeneousComponent_eq_self h3,
        MvPolynomial.homogeneousComponent_eq_zero 3 _ (by omega), add_zero]
    have hlin_deg : (MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1 +
        MvPolynomial.C γ : R).totalDegree = 1 := by
      have hle1 : (MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1 +
          MvPolynomial.C γ : R).totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
        · exact (MvPolynomial.totalDegree_mul _ _).trans
            (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
      have hge1 : 1 ≤ (MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1 +
          MvPolynomial.C γ : R).totalDegree := by
        rcases hab with ha | hb
        · have hc : (MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1 +
              MvPolynomial.C γ : R).coeff (Finsupp.single 0 1) = α := by
            have hne1 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := by
              intro h; have := DFunLike.congr_fun h 0; simp at this
            have hne2 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
              intro h; have := DFunLike.congr_fun h 0; simp at this
            simp [MvPolynomial.coeff_X, hne1, hne2]
          have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (by rw [hc]; exact ha))
          rw [fin2_finsupp_sum] at this; simpa using this
        · have hc : (MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1 +
              MvPolynomial.C γ : R).coeff (Finsupp.single 1 1) = β := by
            have hne1 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
              intro h; have := DFunLike.congr_fun h 1; simp at this
            have hne2 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
              intro h; have := DFunLike.congr_fun h 1; simp at this
            simp [MvPolynomial.coeff_X, hne1, hne2]
          have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (by rw [hc]; exact hb))
          rw [fin2_finsupp_sum] at this; simpa using this
      omega
    have hQ_ne : Q ≠ 0 := fun h0 => hWK_ne (by rw [hQ, h0, mul_zero])
    have hQ_deg : Q.totalDegree = 2 := by
      have hL_ne : (MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1 +
          MvPolynomial.C γ : R) ≠ 0 := fun h0 => by rw [h0, MvPolynomial.totalDegree_zero] at hlin_deg; omega
      have := MvPolynomial.totalDegree_mul_of_isDomain hL_ne hQ_ne
      rw [← hQ, hWK_deg, hlin_deg] at this; omega
    have hW3_zero : MvPolynomial.eval ![-β, α] (MvPolynomial.homogeneousComponent 3 WK) = 0 := by
      let L1 : R := MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1
      let Q2 : R := MvPolynomial.homogeneousComponent 2 Q
      let Qlow : R := MvPolynomial.homogeneousComponent 0 Q + MvPolynomial.homogeneousComponent 1 Q
      have hQ_split : Q = Qlow + Q2 := by
        have hsum := MvPolynomial.sum_homogeneousComponent Q
        rw [hQ_deg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_zero, zero_add] at hsum
        exact hsum.symm
      have hL1_hom : L1.IsHomogeneous 1 :=
        MvPolynomial.IsHomogeneous.add
          (by simpa using (MvPolynomial.isHomogeneous_C _ α).mul (MvPolynomial.isHomogeneous_X K 0))
          (by simpa using (MvPolynomial.isHomogeneous_C _ β).mul (MvPolynomial.isHomogeneous_X K 1))
      have hQ2_hom : Q2.IsHomogeneous 2 := MvPolynomial.homogeneousComponent_isHomogeneous 2 Q
      have hQlow_deg : Qlow.totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact ((MvPolynomial.homogeneousComponent_isHomogeneous 0 Q).totalDegree_le).trans (by omega)
        · exact (MvPolynomial.homogeneousComponent_isHomogeneous 1 Q).totalDegree_le
      have hlow_prod : (L1 * Qlow + MvPolynomial.C γ * Q).totalDegree ≤ 2 := by
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have := hL1_hom.totalDegree_le; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add, hQ_deg]
      have hhc3 : MvPolynomial.homogeneousComponent 3 WK = L1 * Q2 := by
        have heq : WK = L1 * Q2 + (L1 * Qlow + MvPolynomial.C γ * Q) := by
          rw [hQ, hQ_split]; dsimp only [L1]; ring
        rw [heq, map_add,
          MvPolynomial.homogeneousComponent_eq_self (by simpa using hL1_hom.mul hQ2_hom),
          MvPolynomial.homogeneousComponent_eq_zero 3 _ (by omega), add_zero]
      rw [hhc3, map_mul]
      have hL1_0 : MvPolynomial.eval ![-β, α] L1 = 0 := by
        simp only [L1, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      rw [hL1_0, zero_mul]
    rw [hW3] at hW3_zero
    simp only [map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_eq_zero, neg_eq_zero,
      or_iff_right hdK] at hW3_zero
    have hev_zero : ∀ u v : K, α * u + β * v + γ = 0 → MvPolynomial.eval ![u, v] WK = 0 := by
      intro u v huv
      rw [hQ, map_mul]
      have hL0 : MvPolynomial.eval ![u, v]
          (MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1 +
            MvPolynomial.C γ) = 0 := by
        simpa using huv
      rw [hL0, zero_mul]
    have hP1K : (algebraMap ℚ K y1) ^ 2 = (algebraMap ℚ K x1) ^ 3 +
        algebraMap ℚ K a * algebraMap ℚ K x1 + algebraMap ℚ K b := by
      have := congrArg (algebraMap ℚ K) hP1_eq; simpa using this
    have hP2K : (algebraMap ℚ K y2) ^ 2 = (algebraMap ℚ K x2) ^ 3 +
        algebraMap ℚ K a * algebraMap ℚ K x2 + algebraMap ℚ K b := by
      have := congrArg (algebraMap ℚ K) hP2_eq; simpa using this
    have hdiscK : 4 * (algebraMap ℚ K a) ^ 3 + 27 * (algebraMap ℚ K b) ^ 2 ≠ 0 := by
      intro h0
      apply hdisc
      exact (map_eq_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mp (by simpa using h0)
    rcases hW3_zero with (hβ | hα) | hαβ
    · have hα_ne : α ≠ 0 := hab.resolve_right (not_not.mpr hβ)
      let u0 : K := -γ / α
      have hW_v : ∀ v : K, MvPolynomial.eval ![u0, v] WK = 0 := by
        intro v; apply hev_zero; dsimp [u0]; rw [hβ]; field_simp [hα_ne]; ring
      have hev_W : ∀ v : K,
          (algebraMap ℚ K d * u0 + algebraMap ℚ K (y1 + y2)) * v ^ 2 +
          (-algebraMap ℚ K d * u0 ^ 2 - 2 * algebraMap ℚ K (y1 + y2) * u0 -
            algebraMap ℚ K d * algebraMap ℚ K (x1 + 2 * x2)) * v +
          (algebraMap ℚ K (y1 + y2) * u0 ^ 2 +
            algebraMap ℚ K d * algebraMap ℚ K (2 * x1 + x2) * u0 +
            algebraMap ℚ K d * algebraMap ℚ K (y1 - y2)) = 0 := by
        intro v
        have h := hW_v v
        simp only [WK, fW, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
          MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
        linear_combination h
      have hv0 := hev_W 0
      have hv1 := hev_W 1
      have hvm1 := hev_W (-1)
      have hc2 : algebraMap ℚ K d * u0 + algebraMap ℚ K (y1 + y2) = 0 := by
        linear_combination (hv1 + hvm1 - 2 * hv0) / 2
      have hc1 : -algebraMap ℚ K d * u0 ^ 2 - 2 * algebraMap ℚ K (y1 + y2) * u0 -
          algebraMap ℚ K d * algebraMap ℚ K (x1 + 2 * x2) = 0 := by
        linear_combination (hv1 - hvm1) / 2
      have hc0 : algebraMap ℚ K (y1 + y2) * u0 ^ 2 +
          algebraMap ℚ K d * algebraMap ℚ K (2 * x1 + x2) * u0 +
          algebraMap ℚ K d * algebraMap ℚ K (y1 - y2) = 0 := by
        linear_combination hv0
      have hu0_eq : u0 = -algebraMap ℚ K (y1 + y2) / algebraMap ℚ K d := by
        field_simp [hdK]; linear_combination hc2
      rw [hu0_eq] at hc1 hc0
      have hs1 : -(algebraMap ℚ K x1) ^ 3 + 3 * algebraMap ℚ K x1 * (algebraMap ℚ K x2) ^ 2 -
          2 * (algebraMap ℚ K x2) ^ 3 + (algebraMap ℚ K y1) ^ 2 +
          2 * algebraMap ℚ K y1 * algebraMap ℚ K y2 + (algebraMap ℚ K y2) ^ 2 = 0 := by
        have h1 : (algebraMap ℚ K d) * (-algebraMap ℚ K d *
            (-algebraMap ℚ K (y1 + y2) / algebraMap ℚ K d) ^ 2 -
            2 * algebraMap ℚ K (y1 + y2) * (-algebraMap ℚ K (y1 + y2) / algebraMap ℚ K d) -
            algebraMap ℚ K d * algebraMap ℚ K (x1 + 2 * x2)) = 0 := by rw [hc1, mul_zero]
        field_simp [hdK] at h1
        simp only [d, map_sub, map_add, map_mul, map_ofNat] at h1
        linear_combination h1
      have hs0 : -(algebraMap ℚ K x1) ^ 3 * algebraMap ℚ K y1 -
          3 * (algebraMap ℚ K x1) ^ 3 * algebraMap ℚ K y2 +
          6 * (algebraMap ℚ K x1) ^ 2 * algebraMap ℚ K x2 * algebraMap ℚ K y2 +
          3 * algebraMap ℚ K x1 * (algebraMap ℚ K x2) ^ 2 * algebraMap ℚ K y1 -
          3 * algebraMap ℚ K x1 * (algebraMap ℚ K x2) ^ 2 * algebraMap ℚ K y2 -
          2 * (algebraMap ℚ K x2) ^ 3 * algebraMap ℚ K y1 +
          (algebraMap ℚ K y1) ^ 3 + 3 * (algebraMap ℚ K y1) ^ 2 * algebraMap ℚ K y2 +
          3 * algebraMap ℚ K y1 * (algebraMap ℚ K y2) ^ 2 + (algebraMap ℚ K y2) ^ 3 = 0 := by
        have h0 : (algebraMap ℚ K d) ^ 2 * (algebraMap ℚ K (y1 + y2) *
            (-algebraMap ℚ K (y1 + y2) / algebraMap ℚ K d) ^ 2 +
            algebraMap ℚ K d * algebraMap ℚ K (2 * x1 + x2) *
              (-algebraMap ℚ K (y1 + y2) / algebraMap ℚ K d) +
            algebraMap ℚ K d * algebraMap ℚ K (y1 - y2)) = 0 := by rw [hc0, mul_zero]
        field_simp [hdK] at h0
        simp only [d, map_sub, map_add, map_mul, map_ofNat] at h0
        linear_combination h0
      have hy2_zero : algebraMap ℚ K y2 = 0 := by
        have h2y2 : -2 * algebraMap ℚ K y2 * (algebraMap ℚ K d) ^ 3 = 0 := by
          simp only [d, map_sub]
          linear_combination hs0 - (algebraMap ℚ K y1 + algebraMap ℚ K y2) * hs1
        have hne2d : (-2 : K) * (algebraMap ℚ K d) ^ 3 ≠ 0 :=
          mul_ne_zero (by norm_num) (pow_ne_zero 3 hdK)
        have : (-2 * (algebraMap ℚ K d) ^ 3) * algebraMap ℚ K y2 = 0 := by linear_combination h2y2
        exact (mul_eq_zero.mp this).resolve_left hne2d
      have h3x2 : 3 * (algebraMap ℚ K x2) ^ 2 + algebraMap ℚ K a = 0 := by
        have hmul : algebraMap ℚ K d * (3 * (algebraMap ℚ K x2) ^ 2 + algebraMap ℚ K a) = 0 := by
          simp only [d, map_sub]
          linear_combination -hP1K + hP2K + hs1 -
            2 * (algebraMap ℚ K y1 + algebraMap ℚ K y2) * hy2_zero
        exact (mul_eq_zero.mp hmul).resolve_left hdK
      have hroot2 : (algebraMap ℚ K x2) ^ 3 + algebraMap ℚ K a * algebraMap ℚ K x2 +
          algebraMap ℚ K b = 0 := by
        linear_combination -hP2K + algebraMap ℚ K y2 * hy2_zero
      apply hdiscK
      have ha : algebraMap ℚ K a = -3 * (algebraMap ℚ K x2) ^ 2 := by linear_combination h3x2
      have hb : algebraMap ℚ K b = 2 * (algebraMap ℚ K x2) ^ 3 := by
        linear_combination hroot2 - algebraMap ℚ K x2 * h3x2
      rw [ha, hb]; ring
    · have hβ_ne : β ≠ 0 := hab.resolve_left (not_not.mpr hα)
      let v0 : K := -γ / β
      have hW_u : ∀ u : K, MvPolynomial.eval ![u, v0] WK = 0 := by
        intro u; apply hev_zero; dsimp [v0]; rw [hα]; field_simp [hβ_ne]; ring
      have hev_W : ∀ u : K,
          (-algebraMap ℚ K d * v0 + algebraMap ℚ K (y1 + y2)) * u ^ 2 +
          (algebraMap ℚ K d * v0 ^ 2 - 2 * algebraMap ℚ K (y1 + y2) * v0 +
            algebraMap ℚ K d * algebraMap ℚ K (2 * x1 + x2)) * u +
          (algebraMap ℚ K (y1 + y2) * v0 ^ 2 -
            algebraMap ℚ K d * algebraMap ℚ K (x1 + 2 * x2) * v0 +
            algebraMap ℚ K d * algebraMap ℚ K (y1 - y2)) = 0 := by
        intro u
        have h := hW_u u
        simp only [WK, fW, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
          MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
        linear_combination h
      have hu0 := hev_W 0
      have hu1 := hev_W 1
      have hum1 := hev_W (-1)
      have hc2 : -algebraMap ℚ K d * v0 + algebraMap ℚ K (y1 + y2) = 0 := by
        linear_combination (hu1 + hum1 - 2 * hu0) / 2
      have hc1 : algebraMap ℚ K d * v0 ^ 2 - 2 * algebraMap ℚ K (y1 + y2) * v0 +
          algebraMap ℚ K d * algebraMap ℚ K (2 * x1 + x2) = 0 := by
        linear_combination (hu1 - hum1) / 2
      have hc0 : algebraMap ℚ K (y1 + y2) * v0 ^ 2 -
          algebraMap ℚ K d * algebraMap ℚ K (x1 + 2 * x2) * v0 +
          algebraMap ℚ K d * algebraMap ℚ K (y1 - y2) = 0 := by
        linear_combination hu0
      have hv0_eq : v0 = algebraMap ℚ K (y1 + y2) / algebraMap ℚ K d := by
        field_simp [hdK]; linear_combination -hc2
      rw [hv0_eq] at hc1 hc0
      have hs1 : 2 * (algebraMap ℚ K x1) ^ 3 - 3 * (algebraMap ℚ K x1) ^ 2 * algebraMap ℚ K x2 +
          (algebraMap ℚ K x2) ^ 3 - (algebraMap ℚ K y1) ^ 2 -
          2 * algebraMap ℚ K y1 * algebraMap ℚ K y2 - (algebraMap ℚ K y2) ^ 2 = 0 := by
        have h1 : (algebraMap ℚ K d) * (algebraMap ℚ K d *
            (algebraMap ℚ K (y1 + y2) / algebraMap ℚ K d) ^ 2 -
            2 * algebraMap ℚ K (y1 + y2) * (algebraMap ℚ K (y1 + y2) / algebraMap ℚ K d) +
            algebraMap ℚ K d * algebraMap ℚ K (2 * x1 + x2)) = 0 := by rw [hc1, mul_zero]
        field_simp [hdK] at h1
        simp only [d, map_sub, map_add, map_mul, map_ofNat] at h1
        linear_combination h1
      have hs0 : (algebraMap ℚ K y1 + algebraMap ℚ K y2) ^ 3 -
          (algebraMap ℚ K x1 - algebraMap ℚ K x2) ^ 2 * (algebraMap ℚ K x1 + 2 * algebraMap ℚ K x2) *
            (algebraMap ℚ K y1 + algebraMap ℚ K y2) +
          (algebraMap ℚ K x1 - algebraMap ℚ K x2) ^ 3 * (algebraMap ℚ K y1 - algebraMap ℚ K y2) = 0 := by
        have h0 : (algebraMap ℚ K d) ^ 2 * (algebraMap ℚ K (y1 + y2) *
            (algebraMap ℚ K (y1 + y2) / algebraMap ℚ K d) ^ 2 -
            algebraMap ℚ K d * algebraMap ℚ K (x1 + 2 * x2) *
              (algebraMap ℚ K (y1 + y2) / algebraMap ℚ K d) +
            algebraMap ℚ K d * algebraMap ℚ K (y1 - y2)) = 0 := by rw [hc0, mul_zero]
        field_simp [hdK] at h0
        simp only [d, map_sub, map_add, map_mul, map_ofNat] at h0
        linear_combination h0
      have hy1_zero : algebraMap ℚ K y1 = 0 := by
        have h2y1 : 2 * algebraMap ℚ K y1 * (algebraMap ℚ K d) ^ 3 = 0 := by
          simp only [d, map_sub]
          linear_combination hs0 + (algebraMap ℚ K y1 + algebraMap ℚ K y2) * hs1
        have hne2d : (2 : K) * (algebraMap ℚ K d) ^ 3 ≠ 0 :=
          mul_ne_zero two_ne_zero (pow_ne_zero 3 hdK)
        have : (2 * (algebraMap ℚ K d) ^ 3) * algebraMap ℚ K y1 = 0 := by linear_combination h2y1
        exact (mul_eq_zero.mp this).resolve_left hne2d
      have h3x1 : 3 * (algebraMap ℚ K x1) ^ 2 + algebraMap ℚ K a = 0 := by
        have hmul : algebraMap ℚ K d * (3 * (algebraMap ℚ K x1) ^ 2 + algebraMap ℚ K a) = 0 := by
          simp only [d, map_sub]
          linear_combination -hP1K + hP2K + hs1 +
            2 * (algebraMap ℚ K y1 + algebraMap ℚ K y2) * hy1_zero
        exact (mul_eq_zero.mp hmul).resolve_left hdK
      have hroot1 : (algebraMap ℚ K x1) ^ 3 + algebraMap ℚ K a * algebraMap ℚ K x1 +
          algebraMap ℚ K b = 0 := by
        linear_combination -hP1K + algebraMap ℚ K y1 * hy1_zero
      apply hdiscK
      have ha : algebraMap ℚ K a = -3 * (algebraMap ℚ K x1) ^ 2 := by linear_combination h3x1
      have hb : algebraMap ℚ K b = 2 * (algebraMap ℚ K x1) ^ 3 := by
        linear_combination hroot1 - algebraMap ℚ K x1 * h3x1
      rw [ha, hb]; ring
    · have hβα : β = -α := by linear_combination -hαβ
      have hα_ne : α ≠ 0 := by
        intro h0; exact hab.elim (fun h => h h0) (fun h => h (by rw [hβα, h0, neg_zero]))
      let c : K := -γ / α
      have hW_v : ∀ v : K, MvPolynomial.eval ![v + c, v] WK = 0 := by
        intro v; apply hev_zero; dsimp [c]; rw [hβα]; field_simp [hα_ne]; ring
      have hev_W : ∀ v : K,
          (-algebraMap ℚ K d * c) * v ^ 2 +
          (-algebraMap ℚ K d * c ^ 2 + (algebraMap ℚ K d) ^ 2) * v +
          (algebraMap ℚ K (y1 + y2) * c ^ 2 +
            algebraMap ℚ K d * algebraMap ℚ K (2 * x1 + x2) * c +
            algebraMap ℚ K d * algebraMap ℚ K (y1 - y2)) = 0 := by
        intro v
        have h := hW_v v
        simp only [WK, fW, map_add, map_sub, map_mul, map_pow, map_neg, MvPolynomial.map_C,
          MvPolynomial.map_X, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, d] at h ⊢
        simp only [map_sub, map_add, map_mul, map_ofNat] at h ⊢
        linear_combination h
      have hv0 := hev_W 0
      have hv1 := hev_W 1
      have hvm1 := hev_W (-1)
      have hc2 : -algebraMap ℚ K d * c = 0 := by linear_combination (hv1 + hvm1 - 2 * hv0) / 2
      have hc1 : -algebraMap ℚ K d * c ^ 2 + (algebraMap ℚ K d) ^ 2 = 0 := by
        linear_combination (hv1 - hvm1) / 2
      have hc0 : c = 0 := (mul_eq_zero.mp hc2).resolve_left (neg_ne_zero.mpr hdK)
      rw [hc0, zero_pow two_ne_zero, mul_zero, zero_add] at hc1
      exact pow_ne_zero 2 hdK hc1
  change Irreducible WK
  refine ⟨fun hU => by
      have := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hU).2; omega,
    fun P Q hPQ => ?_⟩
  by_contra hneither
  push Not at hneither
  have hPne : P ≠ 0 := fun h0 => hWK_ne (by rw [hPQ, h0, zero_mul])
  have hQne : Q ≠ 0 := fun h0 => hWK_ne (by rw [hPQ, h0, mul_zero])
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
  have hsum : P.totalDegree + Q.totalDegree = 3 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hPne hQne, ← hPQ, hWK_deg]
  have hexpand1 : ∀ L : R, L.totalDegree = 1 →
      ∃ α β γ : K, (α ≠ 0 ∨ β ≠ 0) ∧
        L = MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1 + MvPolynomial.C γ := by
    intro L hL
    refine ⟨L.coeff (Finsupp.single 0 1), L.coeff (Finsupp.single 1 1), L.coeff 0, ?_, ?_⟩
    · by_contra hboth
      push Not at hboth
      have hle0 : L.totalDegree ≤ 0 := by
        unfold MvPolynomial.totalDegree
        apply Finset.sup_le
        intro m hm
        have hm1 : m 0 + m 1 ≤ 1 := by
          have := MvPolynomial.le_totalDegree hm
          rw [fin2_finsupp_sum, hL] at this; exact this
        have h0 : m 0 = 0 ∧ m 1 = 0 := by
          by_contra hne
          have hcases : m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 := by
            by_cases hm0 : m 0 = 1
            · left; ext j; fin_cases j <;> simp [hm0] <;> omega
            · right; ext j; fin_cases j <;> simp <;> omega
          rcases hcases with rfl | rfl
          · exact MvPolynomial.mem_support_iff.mp hm hboth.1
          · exact MvPolynomial.mem_support_iff.mp hm hboth.2
        rw [fin2_finsupp_sum]; omega
      omega
    · ext m
      have hne10 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
        intro h; have := DFunLike.congr_fun h 0; simp at this
      have hne01 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := Ne.symm hne10
      have hne00 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro h; have := DFunLike.congr_fun h 0; simp at this
      have hne02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
        intro h; have := DFunLike.congr_fun h 1; simp at this
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X, MvPolynomial.coeff_C]
      by_cases hm1 : m 0 + m 1 ≤ 1
      · by_cases hm0 : m 0 = 1
        · have hmeq : m = Finsupp.single 0 1 := by ext j; fin_cases j <;> simp [hm0] <;> omega
          subst hmeq; simp [hne01, hne00]
        · by_cases hm1' : m 1 = 1
          · have hmeq : m = Finsupp.single 1 1 := by ext j; fin_cases j <;> simp [hm1'] <;> omega
            subst hmeq; simp [hne10, hne02]
          · have hmeq : m = 0 := by ext j; fin_cases j <;> simp <;> omega
            subst hmeq; simp [hne00.symm, hne02.symm]
      · have hcm0 : L.coeff m = 0 := by
          by_contra hne
          have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
          rw [fin2_finsupp_sum, hL] at this; omega
        have hneA : Finsupp.single (0 : Fin 2) 1 ≠ m := fun h => hm1 (by rw [← h]; simp)
        have hneB : Finsupp.single (1 : Fin 2) 1 ≠ m := fun h => hm1 (by rw [← h]; simp)
        have hneC : (0 : Fin 2 →₀ ℕ) ≠ m := fun h => hm1 (by rw [← h]; simp)
        simp [hcm0, hneA, hneB, hneC]
  by_cases hP1 : P.totalDegree = 1
  · obtain ⟨α, β, γ, hab, hPeq⟩ := hexpand1 P hP1
    exact hno_lin α β γ hab ⟨Q, hPeq ▸ hPQ⟩
  · have hQ1 : Q.totalDegree = 1 := by omega
    obtain ⟨α, β, γ, hab, hQeq⟩ := hexpand1 Q hQ1
    exact hno_lin α β γ hab ⟨P, by rw [← hQeq, mul_comm, hPQ]⟩

private lemma subcase3b_card {E w0 : L} {p q : M} {ce cw Np Nq a b x1 y1 x2 y2 : ℚ}
    (hce : 0 < ce) (hcw_pos : 0 < cw) (hNp : 0 < Np) (hNq : 0 < Nq)
    (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hP1_eq : y1 ^ 2 = x1 ^ 3 + a * x1 + b)
    (hP2_eq : y2 ^ 2 = x2 ^ 3 + a * x2 + b)
    (hx_eq : x1 ≠ x2)
    (hrat_E : rat E = MvPolynomial.C ce *
      (MvPolynomial.X 1 ^ 2 - (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 +
        MvPolynomial.C b)))
    (hrat_w0 : rat w0 = MvPolynomial.C cw *
      (-MvPolynomial.C (x1 - x2) * MvPolynomial.X 0 * MvPolynomial.X 1 *
          (MvPolynomial.X 0 - MvPolynomial.X 1) +
        MvPolynomial.C (y1 + y2) * (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2 +
        MvPolynomial.C (x1 - x2) * (MvPolynomial.C (2 * x1 + x2) * MvPolynomial.X 0 -
          MvPolynomial.C (x1 + 2 * x2) * MvPolynomial.X 1 + MvPolynomial.C (y1 - y2))))
    (hp0 : rat p.1 = MvPolynomial.C Np *
      ((MvPolynomial.X 0 - MvPolynomial.C x1) * (MvPolynomial.X 0 - MvPolynomial.C x2) *
        (MvPolynomial.C (x1 - x2) * MvPolynomial.X 1 + MvPolynomial.C (y1 - y2) * MvPolynomial.X 0 +
          MvPolynomial.C (x1 * y2 - x2 * y1))))
    (hq0 : rat q.1 = MvPolynomial.C Nq *
      ((MvPolynomial.X 0 - MvPolynomial.X 1) *
        (MvPolynomial.C (x1 - x2) * MvPolynomial.X 0 + MvPolynomial.C (y1 - y2)) *
        (MvPolynomial.C (x1 - x2) * MvPolynomial.X 1 + MvPolynomial.C (y1 - y2)))) :
    (X E p).ncard = (X w0 q).ncard + 2 := by
  classical
  let d : ℚ := x1 - x2
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hx_eq
  let s : ℚ := -(y1 - y2) / d
  let x3 : ℚ := s ^ 2 - x1 - x2
  let y3 : ℚ := s * (x3 - x1) - y1
  have hL12Q : ∀ x y : ℚ, d * y + (y1 - y2) * x + (x1 * y2 - x2 * y1) = 0 ↔ y = s * (x - x1) - y1 := by
    intro x y
    dsimp only [s, d]
    constructor
    · intro h; field_simp [hd_ne]; linear_combination h
    · intro h; rw [h]; field_simp [hd_ne]; ring
  have hL12_cub' : ∀ x : ℚ, (s * (x - x1) - y1) ^ 2 - (x ^ 3 + a * x + b) =
      -(x - x1) * (x - x2) * (x - x3) := by
    intro x
    have hab_elim : d * ((s * (x - x1) - y1) ^ 2 - (x ^ 3 + a * x + b) +
        (x - x1) * (x - x2) * (x - x3)) =
        (x - x2) * (y1 ^ 2 - (x1 ^ 3 + a * x1 + b)) -
        (x - x1) * (y2 ^ 2 - (x2 ^ 3 + a * x2 + b)) := by
      dsimp only [x3, s, d]; field_simp [hd_ne]; ring
    rw [hP1_eq, hP2_eq, sub_self, sub_self, mul_zero, mul_zero, sub_self] at hab_elim
    have := (mul_eq_zero.mp hab_elim).resolve_left hd_ne
    linarith
  have hy1_x3 : y1 = 0 → x3 ≠ x1 := by
    intro hy1 hx31
    have hmul : d ^ 2 * (x3 - x1) = -d * (3 * x1 ^ 2 + a) := by
      have hrel : d ^ 2 * (x3 - x1) + d * (3 * x1 ^ 2 + a) =
          (y2 ^ 2 - (x2 ^ 3 + a * x2 + b)) - (y1 ^ 2 - (x1 ^ 3 + a * x1 + b)) -
          2 * y1 * y2 + 2 * y1 ^ 2 := by
        dsimp only [x3, s, d]; field_simp [hd_ne]; ring
      linear_combination hrel + hP2_eq - hP1_eq - 2 * y2 * hy1 + 2 * y1 * hy1
    rw [hx31, sub_self, mul_zero] at hmul
    have h30 : 3 * x1 ^ 2 + a = 0 := (mul_eq_zero.mp hmul.symm).resolve_left (neg_ne_zero.mpr hd_ne)
    rw [hy1, zero_pow two_ne_zero] at hP1_eq
    exact three_sq_add_ne_zero hdisc hP1_eq.symm h30
  have hy2_x3 : y2 = 0 → x3 ≠ x2 := by
    intro hy2 hx32
    have hmul : d ^ 2 * (x3 - x2) = d * (3 * x2 ^ 2 + a) := by
      have hrel : d ^ 2 * (x3 - x2) - d * (3 * x2 ^ 2 + a) =
          (y1 ^ 2 - (x1 ^ 3 + a * x1 + b)) - (y2 ^ 2 - (x2 ^ 3 + a * x2 + b)) -
          2 * y1 * y2 + 2 * y2 ^ 2 := by
        dsimp only [x3, s, d]; field_simp [hd_ne]; ring
      linear_combination hrel + hP1_eq - hP2_eq - 2 * y1 * hy2 + 2 * y2 * hy2
    rw [hx32, sub_self, mul_zero] at hmul
    have h30 : 3 * x2 ^ 2 + a = 0 := (mul_eq_zero.mp hmul.symm).resolve_left hd_ne
    rw [hy2, zero_pow two_ne_zero] at hP2_eq
    exact three_sq_add_ne_zero hdisc hP2_eq.symm h30
  have hXp_set : X E p = ({(x1, y1), (x1, -y1)} ∪ {(x2, y2), (x2, -y2)}) ∪ {(x3, y3)} := by
    ext ⟨x, y⟩
    simp only [X, Z, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    change (evQ E (x, y) = 0 ∧ evQ p.1 (x, y) = 0) ↔ _
    rw [evQ_of_rat_mul hrat_E, evQ_of_rat_mul hp0, mul_eq_zero, or_iff_right hce.ne',
      mul_eq_zero, or_iff_right hNp.ne']
    simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_X,
      MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, mul_eq_zero, sub_eq_zero]
    constructor
    · rintro ⟨hE, (rfl | rfl) | hL⟩
      · have hsq : y ^ 2 = y1 ^ 2 := by linarith [hP1_eq]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
        · left; left; left; exact ⟨rfl, rfl⟩
        · left; left; right; exact ⟨rfl, rfl⟩
      · have hsq : y ^ 2 = y2 ^ 2 := by linarith [hP2_eq]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
        · left; right; left; exact ⟨rfl, rfl⟩
        · left; right; right; exact ⟨rfl, rfl⟩
      · have hy : y = s * (x - x1) - y1 := (hL12Q x y).mp hL
        subst hy
        rw [← sub_eq_zero, hL12_cub' x] at hE
        simp only [mul_eq_zero, neg_eq_zero, sub_eq_zero] at hE
        rcases hE with (rfl | rfl) | rfl
        · left; left; right; exact ⟨rfl, by ring⟩
        · left; right; right
          refine ⟨rfl, ?_⟩; dsimp only [s, d]; field_simp [hd_ne]; ring
        · right; exact ⟨rfl, rfl⟩
    · rintro (((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) | ⟨rfl, rfl⟩)
      · exact ⟨by linarith [hP1_eq], Or.inl (Or.inl rfl)⟩
      · exact ⟨by linear_combination hP1_eq, Or.inl (Or.inl rfl)⟩
      · exact ⟨by linarith [hP2_eq], Or.inl (Or.inr rfl)⟩
      · exact ⟨by linear_combination hP2_eq, Or.inl (Or.inr rfl)⟩
      · refine ⟨?_, Or.inr ((hL12Q x3 y3).mpr rfl)⟩
        rw [← sub_eq_zero]; dsimp only [y3]; rw [hL12_cub' x3]; ring
  have hXp_card : (X E p).ncard = 2 + (if y1 ≠ 0 then 1 else 0) + (if y2 ≠ 0 then 1 else 0) +
      (if x3 ≠ x1 ∧ x3 ≠ x2 then 1 else 0) := by
    let S1 : Set (ℚ × ℚ) := {(x1, y1), (x1, -y1)}
    let S2 : Set (ℚ × ℚ) := {(x2, y2), (x2, -y2)}
    have hS1_card : S1.ncard = 1 + if y1 ≠ 0 then 1 else 0 := by
      by_cases hy1 : y1 = 0
      · simp [S1, hy1]
      · rw [Set.ncard_pair (fun h => hy1 (by have := congrArg Prod.snd h; linarith)), if_pos hy1]
    have hS2_card : S2.ncard = 1 + if y2 ≠ 0 then 1 else 0 := by
      by_cases hy2 : y2 = 0
      · simp [S2, hy2]
      · rw [Set.ncard_pair (fun h => hy2 (by have := congrArg Prod.snd h; linarith)), if_pos hy2]
    have hdisj12 : Disjoint S1 S2 := by
      rw [Set.disjoint_left]
      intro u hu1 hu2
      simp only [S1, S2, Set.mem_insert_iff, Set.mem_singleton_iff] at hu1 hu2
      rcases hu1 with rfl | rfl <;> rcases hu2 with h | h <;> exact hx_eq (congrArg Prod.fst h)
    have hS12_card : (S1 ∪ S2).ncard = 2 + (if y1 ≠ 0 then 1 else 0) + (if y2 ≠ 0 then 1 else 0) := by
      rw [Set.ncard_union_eq hdisj12 (by simp [S1]) (by simp [S2]), hS1_card, hS2_card]; omega
    have hmem3 : (x3, y3) ∈ S1 ∪ S2 ↔ x3 = x1 ∨ x3 = x2 := by
      simp only [S1, S2, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)) <;> [exact Or.inl h; exact Or.inl h; exact Or.inr h; exact Or.inr h]
      · rintro (h | h)
        · left; right; refine ⟨h, ?_⟩; dsimp only [y3]; rw [h]; ring
        · right; right; refine ⟨h, ?_⟩; dsimp only [y3, s, d]; rw [h]; field_simp [hd_ne]; ring
    rw [hXp_set]
    by_cases h3 : x3 ≠ x1 ∧ x3 ≠ x2
    · have hnot : (x3, y3) ∉ S1 ∪ S2 := by rw [hmem3]; push Not; exact h3
      rw [Set.union_singleton, Set.ncard_insert_of_notMem hnot (by simp [S1, S2]), hS12_card, if_pos h3]
    · have hmem : (x3, y3) ∈ S1 ∪ S2 := by rw [hmem3]; by_contra hn; push Not at hn; exact h3 hn
      rw [Set.union_singleton, Set.insert_eq_of_mem hmem, hS12_card, if_neg h3, add_zero]
  let u1_star : ℚ := -(2 * x1 ^ 3 - 3 * x1 ^ 2 * x2 + x2 ^ 3 + y1 ^ 2 - y2 ^ 2) / (2 * d * y1)
  let v2_star : ℚ := (x1 ^ 3 - 3 * x1 * x2 ^ 2 + 2 * x2 ^ 3 - y1 ^ 2 + y2 ^ 2) / (2 * d * y2)
  have hXq_iff : ∀ p0 : ℚ × ℚ, p0 ∈ X w0 q ↔
      p0 = (s, s) ∨
      (y1 ≠ 0 ∧ x3 ≠ x1 ∧ p0 = (u1_star, s)) ∨
      (y2 ≠ 0 ∧ x3 ≠ x2 ∧ p0 = (s, v2_star)) := by
    intro ⟨u, v⟩
    simp only [X, Z, Set.mem_inter_iff, Set.mem_ofPred_eq]
    change (evQ w0 (u, v) = 0 ∧ evQ q.1 (u, v) = 0) ↔ _
    rw [evQ_of_rat_mul hrat_w0, evQ_of_rat_mul hq0, mul_eq_zero, or_iff_right hcw_pos.ne',
      mul_eq_zero, or_iff_right hNq.ne']
    simp only [map_sub, map_add, map_mul, map_pow, map_neg,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_eq_zero, sub_eq_zero]
    have hds : ∀ t : ℚ, d * t + (y1 - y2) = 0 ↔ t = s := by
      intro t; dsimp only [s]
      constructor
      · intro h; field_simp [hd_ne]; linarith
      · intro h; rw [h]; field_simp [hd_ne]; ring
    change (-d * u * v * (u - v) + (y1 + y2) * (u - v) ^ 2 +
        d * ((2 * x1 + x2) * u - (x1 + 2 * x2) * v + (y1 - y2)) = 0 ∧
        ((u = v ∨ d * u + (y1 - y2) = 0) ∨ d * v + (y1 - y2) = 0)) ↔ _
    rw [hds u, hds v]
    have hW_uu : -d * u * u * (u - u) + (y1 + y2) * (u - u) ^ 2 +
        d * ((2 * x1 + x2) * u - (x1 + 2 * x2) * u + (y1 - y2)) = d ^ 2 * (u - s) := by
      dsimp only [s, d]; field_simp [hd_ne]; ring
    have hW_sv : -d * s * v * (s - v) + (y1 + y2) * (s - v) ^ 2 +
        d * ((2 * x1 + x2) * s - (x1 + 2 * x2) * v + (y1 - y2)) =
        -(v - s) * (-2 * d * y2 * v + (x1 ^ 3 - 3 * x1 * x2 ^ 2 + 2 * x2 ^ 3 - y1 ^ 2 + y2 ^ 2)) / d := by
      dsimp only [s, d]; field_simp [hd_ne]; ring
    have hW_us : -d * u * s * (u - s) + (y1 + y2) * (u - s) ^ 2 +
        d * ((2 * x1 + x2) * u - (x1 + 2 * x2) * s + (y1 - y2)) =
        (u - s) * (2 * d * y1 * u + (2 * x1 ^ 3 - 3 * x1 ^ 2 * x2 + x2 ^ 3 + y1 ^ 2 - y2 ^ 2)) / d := by
      dsimp only [s, d]; field_simp [hd_ne]; ring
    have hv2_eq_s : y2 ≠ 0 → (v2_star = s ↔ x3 = x2) := by
      intro hy2
      have hdiff : 2 * d * y2 * (v2_star - s) = -d ^ 2 * (x3 - x2) := by
        dsimp only [v2_star, x3, s, d]; field_simp [hd_ne, hy2]; ring
      constructor
      · intro h
        rw [h, sub_self, mul_zero] at hdiff
        have := (mul_eq_zero.mp hdiff.symm).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hd_ne))
        linarith
      · intro h
        rw [h, sub_self, mul_zero] at hdiff
        have := (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hd_ne) hy2)
        linarith
    have hu1_eq_s : y1 ≠ 0 → (u1_star = s ↔ x3 = x1) := by
      intro hy1
      have hdiff : 2 * d * y1 * (u1_star - s) = d ^ 2 * (x3 - x1) := by
        dsimp only [u1_star, x3, s, d]; field_simp [hd_ne, hy1]; ring
      constructor
      · intro h
        rw [h, sub_self, mul_zero] at hdiff
        have := (mul_eq_zero.mp hdiff.symm).resolve_left (pow_ne_zero 2 hd_ne)
        linarith
      · intro h
        rw [h, sub_self, mul_zero] at hdiff
        have := (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hd_ne) hy1)
        linarith
    constructor
    · rintro ⟨hW, (rfl | rfl) | rfl⟩
      · rw [hW_uu] at hW
        have hu : u = s := sub_eq_zero.mp ((mul_eq_zero.mp hW).resolve_left (pow_ne_zero 2 hd_ne))
        subst hu; exact Or.inl rfl
      · rw [hW_sv] at hW
        have hnum := (div_eq_zero_iff.mp hW).resolve_right hd_ne
        rcases mul_eq_zero.mp hnum with hvs | hlin
        · have hv : v = s := sub_eq_zero.mp (neg_eq_zero.mp hvs)
          subst hv; exact Or.inl rfl
        · by_cases hy2 : y2 = 0
          · exfalso
            have hval : x1 ^ 3 - 3 * x1 * x2 ^ 2 + 2 * x2 ^ 3 - y1 ^ 2 + y2 ^ 2 =
                -d * (3 * x2 ^ 2 + a) := by
              have hrel : x1 ^ 3 - 3 * x1 * x2 ^ 2 + 2 * x2 ^ 3 - y1 ^ 2 + y2 ^ 2 +
                  d * (3 * x2 ^ 2 + a) =
                  (y2 ^ 2 - (x2 ^ 3 + a * x2 + b)) - (y1 ^ 2 - (x1 ^ 3 + a * x1 + b)) := by
                dsimp only [d]; ring
              rw [hP1_eq, hP2_eq] at hrel; linarith
            rw [hval, hy2] at hlin
            simp only [mul_zero, zero_mul, neg_zero, zero_add] at hlin
            have h30 := (mul_eq_zero.mp hlin).resolve_left (neg_ne_zero.mpr hd_ne)
            rw [hy2, zero_pow two_ne_zero] at hP2_eq
            exact three_sq_add_ne_zero hdisc hP2_eq.symm h30
          · have hv : v = v2_star := by dsimp [v2_star]; field_simp [hd_ne, hy2]; linarith
            subst hv
            by_cases hx32 : x3 = x2
            · left; rw [(hv2_eq_s hy2).mpr hx32]
            · right; right; exact ⟨hy2, hx32, rfl⟩
      · rw [hW_us] at hW
        have hnum := (div_eq_zero_iff.mp hW).resolve_right hd_ne
        rcases mul_eq_zero.mp hnum with hus | hlin
        · have hu : u = s := sub_eq_zero.mp hus
          subst hu; exact Or.inl rfl
        · by_cases hy1 : y1 = 0
          · exfalso
            have hval : 2 * x1 ^ 3 - 3 * x1 ^ 2 * x2 + x2 ^ 3 + y1 ^ 2 - y2 ^ 2 =
                d * (3 * x1 ^ 2 + a) := by
              have hrel : 2 * x1 ^ 3 - 3 * x1 ^ 2 * x2 + x2 ^ 3 + y1 ^ 2 - y2 ^ 2 -
                  d * (3 * x1 ^ 2 + a) =
                  (y1 ^ 2 - (x1 ^ 3 + a * x1 + b)) - (y2 ^ 2 - (x2 ^ 3 + a * x2 + b)) := by
                dsimp only [d]; ring
              rw [hP1_eq, hP2_eq] at hrel; linarith
            rw [hval, hy1] at hlin
            simp only [mul_zero, zero_mul, zero_add] at hlin
            have h30 := (mul_eq_zero.mp hlin).resolve_left hd_ne
            rw [hy1, zero_pow two_ne_zero] at hP1_eq
            exact three_sq_add_ne_zero hdisc hP1_eq.symm h30
          · have hu : u = u1_star := by dsimp [u1_star]; field_simp [hd_ne, hy1]; linarith
            subst hu
            by_cases hx31 : x3 = x1
            · left; rw [(hu1_eq_s hy1).mpr hx31]
            · right; left; exact ⟨hy1, hx31, rfl⟩
    · rintro (hss | ⟨hy1, hx31, hu1⟩ | ⟨hy2, hx32, hv2⟩)
      · rcases Prod.mk.inj hss with ⟨rfl, rfl⟩
        refine ⟨?_, Or.inl (Or.inl rfl)⟩
        rw [hW_uu]; ring
      · rcases Prod.mk.inj hu1 with ⟨rfl, rfl⟩
        refine ⟨?_, Or.inr rfl⟩
        rw [hW_us]; dsimp only [u1_star]; field_simp [hd_ne, hy1]; ring
      · rcases Prod.mk.inj hv2 with ⟨rfl, rfl⟩
        refine ⟨?_, Or.inl (Or.inr rfl)⟩
        rw [hW_sv]; dsimp only [v2_star]; field_simp [hd_ne, hy2]; ring
  have hXq_card : (X w0 q).ncard = 1 + (if y1 ≠ 0 ∧ x3 ≠ x1 then 1 else 0) +
      (if y2 ≠ 0 ∧ x3 ≠ x2 then 1 else 0) := by
    have hu1_ne_s : y1 ≠ 0 → x3 ≠ x1 → u1_star ≠ s := by
      intro hy1 hx31 heq
      have hdiff : 2 * d * y1 * (u1_star - s) = d ^ 2 * (x3 - x1) := by
        dsimp only [u1_star, x3, s, d]; field_simp [hd_ne, hy1]; ring
      rw [heq, sub_self, mul_zero] at hdiff
      exact hx31 (sub_eq_zero.mp ((mul_eq_zero.mp hdiff.symm).resolve_left (pow_ne_zero 2 hd_ne)))
    have hv2_ne_s : y2 ≠ 0 → x3 ≠ x2 → v2_star ≠ s := by
      intro hy2 hx32 heq
      have hdiff : 2 * d * y2 * (v2_star - s) = -d ^ 2 * (x3 - x2) := by
        dsimp only [v2_star, x3, s, d]; field_simp [hd_ne, hy2]; ring
      rw [heq, sub_self, mul_zero] at hdiff
      exact hx32 (sub_eq_zero.mp ((mul_eq_zero.mp hdiff.symm).resolve_left
        (neg_ne_zero.mpr (pow_ne_zero 2 hd_ne))))
    let A1 : Set (ℚ × ℚ) := if y1 ≠ 0 ∧ x3 ≠ x1 then {(u1_star, s)} else ∅
    let A2 : Set (ℚ × ℚ) := if y2 ≠ 0 ∧ x3 ≠ x2 then {(s, v2_star)} else ∅
    have hset : X w0 q = ({(s, s)} ∪ A1) ∪ A2 := by
      ext p0
      rw [hXq_iff]
      simp only [Set.mem_union, Set.mem_singleton_iff, A1, A2, ← and_assoc]
      by_cases h1 : y1 ≠ 0 ∧ x3 ≠ x1 <;> by_cases h2 : y2 ≠ 0 ∧ x3 ≠ x2 <;>
        simp [h1, h2, or_assoc]
    have hdisj1 : Disjoint ({(s, s)} : Set (ℚ × ℚ)) A1 := by
      dsimp only [A1]; split_ifs with h
      · rw [Set.disjoint_singleton]; intro heq; exact hu1_ne_s h.1 h.2 (congrArg Prod.fst heq).symm
      · exact Set.disjoint_empty _
    have hdisj2 : Disjoint ({(s, s)} ∪ A1) A2 := by
      dsimp only [A2]; split_ifs with h2
      · rw [Set.disjoint_singleton_right]
        simp only [Set.mem_union, Set.mem_singleton_iff, A1]
        rintro (heq | h1)
        · exact hv2_ne_s h2.1 h2.2 (congrArg Prod.snd heq)
        · split_ifs at h1 with hc1
          · rw [Set.mem_singleton_iff] at h1
            exact hv2_ne_s h2.1 h2.2 (congrArg Prod.snd h1)
          · exact h1
      · exact Set.disjoint_empty _
    have hA1_fin : A1.Finite := by dsimp only [A1]; split_ifs <;> simp
    have hA2_fin : A2.Finite := by dsimp only [A2]; split_ifs <;> simp
    have hA1_card : A1.ncard = if y1 ≠ 0 ∧ x3 ≠ x1 then 1 else 0 := by
      dsimp only [A1]; split_ifs <;> simp
    have hA2_card : A2.ncard = if y2 ≠ 0 ∧ x3 ≠ x2 then 1 else 0 := by
      dsimp only [A2]; split_ifs <;> simp
    rw [hset, Set.ncard_union_eq hdisj2 ((Set.finite_singleton _).union hA1_fin) hA2_fin,
      Set.ncard_union_eq hdisj1 (Set.finite_singleton _) hA1_fin,
      Set.ncard_singleton, hA1_card, hA2_card]
  rw [hXp_card, hXq_card]
  by_cases hx31 : x3 = x1
  · have hy1 : y1 ≠ 0 := fun h => hy1_x3 h hx31
    have hx32 : x3 ≠ x2 := fun h => hx_eq (hx31.symm.trans h)
    by_cases hy2 : y2 = 0 <;> simp [hx31, hx32, hy1, hy2, hx_eq, hx_eq.symm]
  · by_cases hx32 : x3 = x2
    · have hy2 : y2 ≠ 0 := fun h => hy2_x3 h hx32
      by_cases hy1 : y1 = 0 <;> simp [hx31, hx32, hy1, hy2, hx_eq, hx_eq.symm]
    · by_cases hy1 : y1 = 0 <;> by_cases hy2 : y2 = 0 <;> simp [hx31, hx32, hy1, hy2, hx_eq, hx_eq.symm]

lemma weierstrass_to_cubic_m3 {E : L} {ce a b : ℚ} {P1 P2 : ℚ × ℚ}
    (hce : 0 < ce) (hE_one : one E) (hE_deg : (poly E).totalDegree = 3)
    (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hrat_E : rat E = MvPolynomial.C ce *
      (MvPolynomial.X 1 ^ 2 - (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 +
        MvPolynomial.C b)))
    (hP1 : P1 ∈ Z E) (hP2 : P2 ∈ Z E) (hP_ne : P1 ≠ P2) :
    ∃ (w0 : L) (p q : M),
      one w0 ∧ (poly w0).totalDegree = 3 ∧ iso E w0 p q ∧
      (X E p).ncard = (X w0 q).ncard + 2 := by
  classical
  rcases P1 with ⟨x1, y1⟩
  rcases P2 with ⟨x2, y2⟩
  have hP1_eq : y1 ^ 2 = x1 ^ 3 + a * x1 + b := by
    have h0 : evQ E (x1, y1) = 0 := hP1
    rw [evQ_of_rat_mul hrat_E, mul_eq_zero, or_iff_right hce.ne'] at h0
    simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    linarith
  have hP2_eq : y2 ^ 2 = x2 ^ 3 + a * x2 + b := by
    have h0 : evQ E (x2, y2) = 0 := hP2
    rw [evQ_of_rat_mul hrat_E, mul_eq_zero, or_iff_right hce.ne'] at h0
    simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    linarith
  by_cases hx_eq : x1 = x2
  · -- Subcase 3a: x1 = x2, y2 = -y1 != 0. Use PGL_3 transform u = 1/(x - x1), v = y/(x - x1)!
    subst hx_eq
    have hy1_ne : y1 ≠ 0 := by
      intro h0
      have hy2_0 : y2 = 0 := by
        rw [h0, zero_pow two_ne_zero] at hP1_eq
        have : y2 ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp this
      exact hP_ne (by rw [h0, hy2_0])
    let A : Matrix (Fin 3) (Fin 3) ℚ := ![![x1, 0, 1], ![0, 1, 0], ![1, 0, 0]]
    let B : Matrix (Fin 3) (Fin 3) ℚ := ![![0, 0, 1], ![0, 1, 0], ![1, 0, -x1]]
    have hAB : A * B = 1 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [A, B]
    have hBA : B * A = 1 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [A, B]
    obtain ⟨w0, cw, p, q, hcw_pos, hrat_w0, hw0_one, hw0_deg, hiso, hcard⟩ :=
      pgl3_transform hE_one hE_deg A B hAB hBA
    -- On E, Dset E = {none} (size 1); on w0, Dset w0 has 3 elements (u = 0 -> v^2*u - 1 = 0 -> none, plus 2 from u^3 + ...? Wait: compute |Dset E| and |Dset w0| directly, OR even simpler: compute |X E p| = 2 and |X w0 q| = 0 directly!)
    have hDE_sing : Dset E = {none} := by
      have hhomE : homog3 (rat E) = MvPolynomial.C ce *
          (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 -
            (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 +
              MvPolynomial.C b * MvPolynomial.X 2 ^ 3)) := by
        apply MvPolynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
        rw [map_homog3 _ (algebraMap ℚ K).injective]
        apply eq_of_isHomogeneous_aeval_one
        · exact homog3_isHomogeneous _ (by
            have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K :=
              Subsingleton.elim _ _
            have : MvPolynomial.map (algebraMap ℚ K) (rat E) = extK E := by
              unfold extK rat; rw [MvPolynomial.map_map, hcomp]
            rw [this, totalDegree_extK, hE_deg])
        · have hX := fun i : Fin 3 => MvPolynomial.isHomogeneous_X K i
          have hC := fun r : K => MvPolynomial.isHomogeneous_C (Fin 3) r
          simp only [map_mul, map_sub, map_add, map_pow, MvPolynomial.map_C, MvPolynomial.map_X]
          refine (by simpa using (hC _).mul (MvPolynomial.IsHomogeneous.sub
            (by simpa using ((hX 1).pow 2).mul (hX 2))
            (MvPolynomial.IsHomogeneous.add
              (MvPolynomial.IsHomogeneous.add (by simpa using (hX 0).pow 3)
                (by simpa using ((hC _).mul (hX 0)).mul ((hX 2).pow 2)))
              (by simpa using (hC _).mul ((hX 2).pow 3)))))
        · rw [aeval_homog3_one, hrat_E]; simp
      ext o
      cases o with
      | none =>
        simp only [Set.mem_singleton_iff, iff_true]
        rw [(Dset_iff_homog3 hE_deg).2, hhomE]; simp
      | some s =>
        simp only [Set.mem_singleton_iff, reduceCtorEq, iff_false]
        rw [(Dset_iff_homog3 hE_deg).1 s, hhomE]
        simp [hce.ne']
    have hDw0_card : (Dset w0).ncard = 3 := by
      -- Dset w0 corresponds to homogeneous degree 3 part of w0: u*v^2 - y1^2 * u^3 = u*(v - y1 u)*(v + y1 u)!
      -- Wait: check directly!
      have hhomE : homog3 (rat E) = MvPolynomial.C ce *
          (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 -
            (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 +
              MvPolynomial.C b * MvPolynomial.X 2 ^ 3)) := by
        apply MvPolynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
        rw [map_homog3 _ (algebraMap ℚ K).injective]
        apply eq_of_isHomogeneous_aeval_one
        · exact homog3_isHomogeneous _ (by
            have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K :=
              Subsingleton.elim _ _
            have : MvPolynomial.map (algebraMap ℚ K) (rat E) = extK E := by
              unfold extK rat; rw [MvPolynomial.map_map, hcomp]
            rw [this, totalDegree_extK, hE_deg])
        · have hX := fun i : Fin 3 => MvPolynomial.isHomogeneous_X K i
          have hC := fun r : K => MvPolynomial.isHomogeneous_C (Fin 3) r
          simp only [map_mul, map_sub, map_add, map_pow, MvPolynomial.map_C, MvPolynomial.map_X]
          refine (by simpa using (hC _).mul (MvPolynomial.IsHomogeneous.sub
            (by simpa using ((hX 1).pow 2).mul (hX 2))
            (MvPolynomial.IsHomogeneous.add
              (MvPolynomial.IsHomogeneous.add (by simpa using (hX 0).pow 3)
                (by simpa using ((hC _).mul (hX 0)).mul ((hX 2).pow 2)))
              (by simpa using (hC _).mul ((hX 2).pow 3)))))
        · rw [aeval_homog3_one, hrat_E]; simp
      have hhom_w0 : homog3 (rat w0) = MvPolynomial.C cw * actMat A (homog3 (rat E)) := by
        apply MvPolynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
        rw [map_homog3 _ (algebraMap ℚ K).injective, map_mul, MvPolynomial.map_C,
          map_actMat, map_homog3 _ (algebraMap ℚ K).injective]
        apply eq_of_isHomogeneous_aeval_one
        · exact homog3_isHomogeneous _ (by
            have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K :=
              Subsingleton.elim _ _
            have : MvPolynomial.map (algebraMap ℚ K) (rat w0) = extK w0 := by
              unfold extK rat; rw [MvPolynomial.map_map, hcomp]
            rw [this, totalDegree_extK, hw0_deg])
        · have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K :=
            Subsingleton.elim _ _
          have hE_eq : MvPolynomial.map (algebraMap ℚ K) (rat E) = extK E := by
            unfold extK rat; rw [MvPolynomial.map_map, hcomp]
          rw [hE_eq]
          simpa using (MvPolynomial.isHomogeneous_C _ (algebraMap ℚ K cw)).mul
            (actMat_isHomogeneous (A.map (algebraMap ℚ K))
              (homog3_isHomogeneous (extK E) (by rw [totalDegree_extK, hE_deg])))
        · rw [aeval_homog3_one, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
          have hcomm : ∀ P : MvPolynomial (Fin 3) ℚ,
              MvPolynomial.map (algebraMap ℚ K)
                (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : QP)] P) =
              MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : R)]
                (MvPolynomial.map (algebraMap ℚ K) P) := by
            intro P
            induction P using MvPolynomial.induction_on with
            | C r => simp
            | add p1 p2 h1 h2 => simp only [map_add, h1, h2]
            | mul_X p1 i h1 => simp only [map_mul, h1, MvPolynomial.aeval_X, MvPolynomial.map_X]; fin_cases i <;> simp
          rw [hrat_w0, map_mul, MvPolynomial.map_C, hcomm, map_actMat,
            map_homog3 _ (algebraMap ℚ K).injective]
      have hDw0_eq : Dset w0 = {none, some y1, some (-y1)} := by
        ext o
        cases o with
        | none =>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, iff_true]
          rw [(Dset_iff_homog3 hw0_deg).2, hhom_w0, map_mul, MvPolynomial.eval_C, eval_actMat, hhomE]
          have hv : A.mulVec ![0, 1, 0] = ![0, 1, 0] := by
            ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          rw [hv]; simp
        | some s =>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, Option.some.injEq, false_or]
          rw [(Dset_iff_homog3 hw0_deg).1 s, hhom_w0, map_mul, MvPolynomial.eval_C, eval_actMat, hhomE]
          have hv : A.mulVec ![1, s, 0] = ![x1, s, 1] := by
            ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          rw [hv]
          simp only [map_mul, map_sub, map_add, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, one_pow, mul_one,
            mul_eq_zero, or_iff_right hcw_pos.ne', or_iff_right hce.ne']
          rw [← hP1_eq, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hDw0_eq]
      have h1 : (none : Option ℚ) ∉ ({some y1, some (-y1)} : Set (Option ℚ)) := by simp
      have h2 : (some y1 : Option ℚ) ≠ some (-y1) := by
        intro h; have := Option.some.inj h; exact hy1_ne (by linarith)
      rw [Set.ncard_insert_of_notMem h1 (by simp), Set.ncard_pair h2]
    refine ⟨w0, p, q, hw0_one, hw0_deg, hiso, ?_⟩
    rw [hDE_sing, Set.ncard_singleton, hDw0_card] at hcard
    omega
  · -- Subcase 3b: x1 != x2.
    let d : ℚ := x1 - x2
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr hx_eq
    have hdK : algebraMap ℚ K d ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hd_ne
    have hceK : algebraMap ℚ K ce ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hce.ne'
    let fW : QP := -MvPolynomial.C d * MvPolynomial.X 0 * MvPolynomial.X 1 *
        (MvPolynomial.X 0 - MvPolynomial.X 1) +
      MvPolynomial.C (y1 + y2) * (MvPolynomial.X 0 - MvPolynomial.X 1) ^ 2 +
      MvPolynomial.C d * (MvPolynomial.C (2 * x1 + x2) * MvPolynomial.X 0 -
        MvPolynomial.C (x1 + 2 * x2) * MvPolynomial.X 1 + MvPolynomial.C (y1 - y2))
    obtain ⟨w0, cw, hcw_pos, hrat_w0, hdeg_w0⟩ := integral_rep fW
    have hcwK : algebraMap ℚ K cw ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hcw_pos.ne'
    obtain ⟨hfW_deg, hWK_irr⟩ := subcase3b_absq hdisc hP1_eq hP2_eq hx_eq
    have hw0_deg : (poly w0).totalDegree = 3 := by rw [hdeg_w0, hfW_deg]
    have hw0_absq : absq w0 := by
      change Irreducible (extK w0)
      rw [extK_of_rat_mul hrat_w0]
      exact (associated_unit_mul_left _ _
        ((isUnit_iff_ne_zero.mpr hcwK).map MvPolynomial.C)).irreducible_iff.mpr hWK_irr
    -- Construct birational maps p : E -> w0 and q : w0 -> E.
    let L12 : QP := MvPolynomial.C d * MvPolynomial.X 1 + MvPolynomial.C (y1 - y2) * MvPolynomial.X 0 +
      MvPolynomial.C (x1 * y2 - x2 * y1)
    let p_den : QP := (MvPolynomial.X 0 - MvPolynomial.C x1) * (MvPolynomial.X 0 - MvPolynomial.C x2) * L12
    let p_u : QP := (MvPolynomial.X 1 + MvPolynomial.C y1) * (MvPolynomial.X 0 - MvPolynomial.C x2) * L12
    let p_v : QP := (MvPolynomial.X 1 + MvPolynomial.C y2) * (MvPolynomial.X 0 - MvPolynomial.C x1) * L12
    obtain ⟨Np, p, hNp, hp0, hp1, hp2⟩ := mkMap_of_QP p_den p_u p_v
    let q_uv : QP := MvPolynomial.X 0 - MvPolynomial.X 1
    let q_u1 : QP := MvPolynomial.C d * MvPolynomial.X 0 + MvPolynomial.C (y1 - y2)
    let q_v1 : QP := MvPolynomial.C d * MvPolynomial.X 1 + MvPolynomial.C (y1 - y2)
    let q_den : QP := q_uv * q_u1 * q_v1
    let q_x : QP := (MvPolynomial.C x1 * MvPolynomial.X 0 - MvPolynomial.C x2 * MvPolynomial.X 1 +
      MvPolynomial.C (y1 - y2)) * q_u1 * q_v1
    let q_y : QP := (MvPolynomial.C d * MvPolynomial.X 0 * MvPolynomial.X 1 -
      MvPolynomial.C y2 * MvPolynomial.X 0 + MvPolynomial.C y1 * MvPolynomial.X 1) * q_u1 * q_v1
    obtain ⟨Nq, q, hNq, hq0, hq1, hq2⟩ := mkMap_of_QP q_den q_x q_y
    have hNpK : algebraMap ℚ K Np ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hNp.ne'
    have hNqK : algebraMap ℚ K Nq ≠ 0 := (map_ne_zero (algebraMap ℚ K)).mpr hNq.ne'
    have hP1K : (algebraMap ℚ K y1) ^ 2 = (algebraMap ℚ K x1) ^ 3 +
        algebraMap ℚ K a * algebraMap ℚ K x1 + algebraMap ℚ K b := by
      have := congrArg (algebraMap ℚ K) hP1_eq; simpa using this
    have hP2K : (algebraMap ℚ K y2) ^ 2 = (algebraMap ℚ K x2) ^ 3 +
        algebraMap ℚ K a * algebraMap ℚ K x2 + algebraMap ℚ K b := by
      have := congrArg (algebraMap ℚ K) hP2_eq; simpa using this
    let L12K (x y : K) : K := algebraMap ℚ K d * y + algebraMap ℚ K (y1 - y2) * x +
      algebraMap ℚ K (x1 * y2 - x2 * y1)
    have hp1_iff : ∀ u : K × K, ev p.1 u = 0 ↔
        u.1 - algebraMap ℚ K x1 = 0 ∨ u.1 - algebraMap ℚ K x2 = 0 ∨ L12K u.1 u.2 = 0 := by
      intro u
      rw [ev_of_rat_mul hp0, mul_eq_zero, or_iff_right hNpK]
      simp only [p_den, L12, L12K, map_mul, map_sub, map_add, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one, mul_eq_zero, or_assoc]
    have hq1_iff : ∀ v : K × K, ev q.1 v = 0 ↔
        v.1 - v.2 = 0 ∨ algebraMap ℚ K d * v.1 + algebraMap ℚ K (y1 - y2) = 0 ∨
          algebraMap ℚ K d * v.2 + algebraMap ℚ K (y1 - y2) = 0 := by
      intro v
      rw [ev_of_rat_mul hq0, mul_eq_zero, or_iff_right hNqK]
      simp only [q_den, q_uv, q_u1, q_v1, map_mul, map_sub, map_add, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one, mul_eq_zero, or_assoc]
    have hact_p : ∀ u : K × K,
        u.1 - algebraMap ℚ K x1 ≠ 0 → u.1 - algebraMap ℚ K x2 ≠ 0 → L12K u.1 u.2 ≠ 0 →
        act p u = ((u.2 + algebraMap ℚ K y1) / (u.1 - algebraMap ℚ K x1),
          (u.2 + algebraMap ℚ K y2) / (u.1 - algebraMap ℚ K x2)) := by
      intro u h1 h2 h3
      unfold act
      rw [ev_of_rat_mul hp0, ev_of_rat_mul hp1, ev_of_rat_mul hp2]
      have hL12_ev : MvPolynomial.aeval ![u.1, u.2] L12 = L12K u.1 u.2 := by
        simp only [L12, L12K, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      simp only [p_den, p_u, p_v, map_mul, map_add, map_sub, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one, hL12_ev]
      ext <;> dsimp only <;> field_simp [hNpK, h1, h2, h3]
    have hact_q : ∀ v : K × K,
        v.1 - v.2 ≠ 0 → algebraMap ℚ K d * v.1 + algebraMap ℚ K (y1 - y2) ≠ 0 →
        algebraMap ℚ K d * v.2 + algebraMap ℚ K (y1 - y2) ≠ 0 →
        act q v = ((algebraMap ℚ K x1 * v.1 - algebraMap ℚ K x2 * v.2 + algebraMap ℚ K (y1 - y2)) / (v.1 - v.2),
          (algebraMap ℚ K d * v.1 * v.2 - algebraMap ℚ K y2 * v.1 + algebraMap ℚ K y1 * v.2) / (v.1 - v.2)) := by
      intro v h1 h2 h3
      unfold act
      rw [ev_of_rat_mul hq0, ev_of_rat_mul hq1, ev_of_rat_mul hq2]
      have hqu1_ev : MvPolynomial.aeval ![v.1, v.2] q_u1 =
          algebraMap ℚ K d * v.1 + algebraMap ℚ K (y1 - y2) := by
        simp only [q_u1, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          Matrix.cons_val_zero]
      have hqv1_ev : MvPolynomial.aeval ![v.1, v.2] q_v1 =
          algebraMap ℚ K d * v.2 + algebraMap ℚ K (y1 - y2) := by
        simp only [q_v1, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          Matrix.cons_val_one, Matrix.cons_val_zero]
      simp only [q_den, q_x, q_y, q_uv, map_mul, map_add, map_sub, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hqu1_ev, hqv1_ev]
      ext <;> dsimp only
      · rw [mul_div_mul_left _ _ hNqK, mul_div_mul_right _ _ h3, mul_div_mul_right _ _ h2]
      · rw [mul_div_mul_left _ _ hNqK, mul_div_mul_right _ _ h3, mul_div_mul_right _ _ h2]
    have hlr : ∀ u ∈ U E p, act p u ∈ U w0 q ∧ act q (act p u) = u := by
      intro u ⟨hu0, hup1⟩
      have hne_all : u.1 - algebraMap ℚ K x1 ≠ 0 ∧ u.1 - algebraMap ℚ K x2 ≠ 0 ∧ L12K u.1 u.2 ≠ 0 := by
        rw [ne_eq, hp1_iff] at hup1; push Not at hup1; exact hup1
      obtain ⟨h1, h2, h3⟩ := hne_all
      have hE0 : u.2 ^ 2 - (u.1 ^ 3 + algebraMap ℚ K a * u.1 + algebraMap ℚ K b) = 0 := by
        rw [ev_of_rat_mul hrat_E] at hu0
        have := (mul_eq_zero.mp hu0).resolve_left hceK; simpa using this
      rw [hact_p u h1 h2 h3]
      let uu := (u.2 + algebraMap ℚ K y1) / (u.1 - algebraMap ℚ K x1)
      let vv := (u.2 + algebraMap ℚ K y2) / (u.1 - algebraMap ℚ K x2)
      have huv_eq : uu - vv = L12K u.1 u.2 / ((u.1 - algebraMap ℚ K x1) * (u.1 - algebraMap ℚ K x2)) := by
        dsimp only [uu, vv, L12K, d]; simp only [map_sub, map_mul]; field_simp [h1, h2]; ring
      have hu1_eq : algebraMap ℚ K d * uu + algebraMap ℚ K (y1 - y2) =
          L12K u.1 u.2 / (u.1 - algebraMap ℚ K x1) := by
        dsimp only [uu, L12K, d]; simp only [map_sub, map_mul]; field_simp [h1]; ring
      have hv1_eq : algebraMap ℚ K d * vv + algebraMap ℚ K (y1 - y2) =
          L12K u.1 u.2 / (u.1 - algebraMap ℚ K x2) := by
        dsimp only [vv, L12K, d]; simp only [map_sub, map_mul]; field_simp [h2]; ring
      have huv_ne : uu - vv ≠ 0 := by rw [huv_eq]; exact div_ne_zero h3 (mul_ne_zero h1 h2)
      have hu1_ne : algebraMap ℚ K d * uu + algebraMap ℚ K (y1 - y2) ≠ 0 := by
        rw [hu1_eq]; exact div_ne_zero h3 h1
      have hv1_ne : algebraMap ℚ K d * vv + algebraMap ℚ K (y1 - y2) ≠ 0 := by
        rw [hv1_eq]; exact div_ne_zero h3 h2
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [ev_of_rat_mul hrat_w0]
        simp only [fW, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, MvPolynomial.aeval_X,
          MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hW0 : -(algebraMap ℚ K d) * uu * vv * (uu - vv) +
            (algebraMap ℚ K y1 + algebraMap ℚ K y2) * (uu - vv) ^ 2 +
            algebraMap ℚ K d * ((2 * algebraMap ℚ K x1 + algebraMap ℚ K x2) * uu -
              (algebraMap ℚ K x1 + 2 * algebraMap ℚ K x2) * vv + (algebraMap ℚ K y1 - algebraMap ℚ K y2)) = 0 := by
          have hmul : (u.1 - algebraMap ℚ K x1) ^ 2 * (u.1 - algebraMap ℚ K x2) ^ 2 *
              (-(algebraMap ℚ K d) * uu * vv * (uu - vv) +
                (algebraMap ℚ K y1 + algebraMap ℚ K y2) * (uu - vv) ^ 2 +
                algebraMap ℚ K d * ((2 * algebraMap ℚ K x1 + algebraMap ℚ K x2) * uu -
                  (algebraMap ℚ K x1 + 2 * algebraMap ℚ K x2) * vv + (algebraMap ℚ K y1 - algebraMap ℚ K y2))) = 0 := by
            dsimp only [uu, vv, d]
            simp only [map_sub, map_add, map_mul, map_ofNat]
            field_simp [h1, h2]
            have hL_elim : algebraMap ℚ K d * (u.2 ^ 2 - u.1 ^ 3) -
                ((algebraMap ℚ K y1 ^ 2 - algebraMap ℚ K x1 ^ 3) -
                  (algebraMap ℚ K y2 ^ 2 - algebraMap ℚ K x2 ^ 3)) * u.1 -
                (algebraMap ℚ K x1 * (algebraMap ℚ K y2 ^ 2 - algebraMap ℚ K x2 ^ 3) -
                  algebraMap ℚ K x2 * (algebraMap ℚ K y1 ^ 2 - algebraMap ℚ K x1 ^ 3)) = 0 := by
              simp only [d, map_sub]
              linear_combination (algebraMap ℚ K x1 - algebraMap ℚ K x2) * hE0 +
                (algebraMap ℚ K x2 - u.1) * hP1K + (u.1 - algebraMap ℚ K x1) * hP2K
            simp only [d, map_sub] at hL_elim
            linear_combination -(u.1 * algebraMap ℚ K y1 - u.1 * algebraMap ℚ K y2 +
              algebraMap ℚ K x1 * u.2 + algebraMap ℚ K x1 * algebraMap ℚ K y2 -
              algebraMap ℚ K x2 * u.2 - algebraMap ℚ K x2 * algebraMap ℚ K y1) * hL_elim
          exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h2))
        rw [hW0, mul_zero]
      · rw [ne_eq, hq1_iff]; push Not; exact ⟨huv_ne, hu1_ne, hv1_ne⟩
      · rw [hact_q (uu, vv) huv_ne hu1_ne hv1_ne]
        ext <;> dsimp only
        · rw [div_eq_iff huv_ne]; dsimp only [uu, vv]; simp only [map_sub]; field_simp [h1, h2]; ring
        · rw [div_eq_iff huv_ne]; dsimp only [uu, vv, d]; simp only [map_sub]; field_simp [h1, h2]; ring
    have hrl : ∀ v ∈ U w0 q, act q v ∈ U E p ∧ act p (act q v) = v := by
      intro v ⟨hv0, hvq1⟩
      have hne_all : v.1 - v.2 ≠ 0 ∧ algebraMap ℚ K d * v.1 + algebraMap ℚ K (y1 - y2) ≠ 0 ∧
          algebraMap ℚ K d * v.2 + algebraMap ℚ K (y1 - y2) ≠ 0 := by
        rw [ne_eq, hq1_iff] at hvq1; push Not at hvq1; exact hvq1
      obtain ⟨h1, h2, h3⟩ := hne_all
      have hW0 : -algebraMap ℚ K d * v.1 * v.2 * (v.1 - v.2) +
          algebraMap ℚ K (y1 + y2) * (v.1 - v.2) ^ 2 +
          algebraMap ℚ K d * (algebraMap ℚ K (2 * x1 + x2) * v.1 -
            algebraMap ℚ K (x1 + 2 * x2) * v.2 + algebraMap ℚ K (y1 - y2)) = 0 := by
        rw [ev_of_rat_mul hrat_w0] at hv0
        have h0 := (mul_eq_zero.mp hv0).resolve_left hcwK
        simp only [fW, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
          MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 ⊢
        exact h0
      rw [hact_q v h1 h2 h3]
      let xe := (algebraMap ℚ K x1 * v.1 - algebraMap ℚ K x2 * v.2 + algebraMap ℚ K (y1 - y2)) / (v.1 - v.2)
      let ye := (algebraMap ℚ K d * v.1 * v.2 - algebraMap ℚ K y2 * v.1 + algebraMap ℚ K y1 * v.2) / (v.1 - v.2)
      have hx1_eq : xe - algebraMap ℚ K x1 = (algebraMap ℚ K d * v.2 + algebraMap ℚ K (y1 - y2)) / (v.1 - v.2) := by
        dsimp only [xe, d]; simp only [map_sub]; field_simp [h1]; ring
      have hx2_eq : xe - algebraMap ℚ K x2 = (algebraMap ℚ K d * v.1 + algebraMap ℚ K (y1 - y2)) / (v.1 - v.2) := by
        dsimp only [xe, d]; simp only [map_sub]; field_simp [h1]; ring
      have hL_eq : L12K xe ye = (algebraMap ℚ K d * v.1 + algebraMap ℚ K (y1 - y2)) *
          (algebraMap ℚ K d * v.2 + algebraMap ℚ K (y1 - y2)) / (v.1 - v.2) := by
        dsimp only [xe, ye, L12K, d]; simp only [map_sub, map_mul]; field_simp [h1]; ring
      have hx1_ne : xe - algebraMap ℚ K x1 ≠ 0 := by rw [hx1_eq]; exact div_ne_zero h3 h1
      have hx2_ne : xe - algebraMap ℚ K x2 ≠ 0 := by rw [hx2_eq]; exact div_ne_zero h2 h1
      have hL_ne : L12K xe ye ≠ 0 := by rw [hL_eq]; exact div_ne_zero (mul_ne_zero h2 h3) h1
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [ev_of_rat_mul hrat_E]
        change algebraMap ℚ K ce * MvPolynomial.aeval ![xe, ye]
          (MvPolynomial.X 1 ^ 2 - (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b)) = 0
        have hevE : MvPolynomial.aeval ![xe, ye]
            (MvPolynomial.X 1 ^ 2 - (MvPolynomial.X 0 ^ 3 + MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b)) =
            ye ^ 2 - (xe ^ 3 + algebraMap ℚ K a * xe + algebraMap ℚ K b) := by
          simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
            Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hevE]
        have hE0 : ye ^ 2 - (xe ^ 3 + algebraMap ℚ K a * xe + algebraMap ℚ K b) = 0 := by
          have hmul : algebraMap ℚ K d * (v.1 - v.2) ^ 3 *
              (ye ^ 2 - (xe ^ 3 + algebraMap ℚ K a * xe + algebraMap ℚ K b)) = 0 := by
            have hW0' : -(algebraMap ℚ K x1 - algebraMap ℚ K x2) * v.1 * v.2 * (v.1 - v.2) +
                (algebraMap ℚ K y1 + algebraMap ℚ K y2) * (v.1 - v.2) ^ 2 +
                (algebraMap ℚ K x1 - algebraMap ℚ K x2) *
                  ((2 * algebraMap ℚ K x1 + algebraMap ℚ K x2) * v.1 -
                    (algebraMap ℚ K x1 + 2 * algebraMap ℚ K x2) * v.2 +
                    (algebraMap ℚ K y1 - algebraMap ℚ K y2)) = 0 := by
              simpa only [d, map_sub, map_add, map_mul, map_ofNat] using hW0
            dsimp only [xe, ye, d]
            simp only [map_sub, map_add, map_mul, map_ofNat]
            field_simp [h1]
            linear_combination
              -((algebraMap ℚ K x1 - algebraMap ℚ K x2) * v.1 + (algebraMap ℚ K y1 - algebraMap ℚ K y2)) *
                ((algebraMap ℚ K x1 - algebraMap ℚ K x2) * v.2 + (algebraMap ℚ K y1 - algebraMap ℚ K y2)) * hW0' +
              (v.1 - v.2) ^ 2 *
                (((algebraMap ℚ K x1 - algebraMap ℚ K x2) * v.1 + (algebraMap ℚ K y1 - algebraMap ℚ K y2)) * hP1K -
                  ((algebraMap ℚ K x1 - algebraMap ℚ K x2) * v.2 + (algebraMap ℚ K y1 - algebraMap ℚ K y2)) * hP2K)
          exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hdK (pow_ne_zero 3 h1))
        rw [hE0, mul_zero]
      · rw [ne_eq, hp1_iff]; push Not; exact ⟨hx1_ne, hx2_ne, hL_ne⟩
      · rw [hact_p (xe, ye) hx1_ne hx2_ne hL_ne]
        ext <;> dsimp only
        · rw [hx1_eq]; dsimp only [ye, d]; simp only [map_sub]
          have h3' : (algebraMap ℚ K x1 - algebraMap ℚ K x2) * v.2 +
              (algebraMap ℚ K y1 - algebraMap ℚ K y2) ≠ 0 := by simpa only [d, map_sub] using h3
          field_simp [h1, h3']; ring
        · rw [hx2_eq]; dsimp only [ye, d]; simp only [map_sub]
          have h2' : (algebraMap ℚ K x1 - algebraMap ℚ K x2) * v.1 +
              (algebraMap ℚ K y1 - algebraMap ℚ K y2) ≠ 0 := by simpa only [d, map_sub] using h2
          field_simp [h1, h2']; ring
    have hUE_nonempty : (U E p).Nonempty := by
      have hnd_lin : ∀ L : R, L ≠ 0 → L.totalDegree ≤ 1 → ¬ extK E ∣ L := by
        intro L hLne hLdeg ⟨r, hr⟩
        have hr_ne : r ≠ 0 := fun h0 => hLne (by rw [hr, h0, mul_zero])
        have hE_ne : extK E ≠ 0 := hE_one.1.ne_zero
        have h3 : 3 ≤ L.totalDegree := by
          rw [hr, MvPolynomial.totalDegree_mul_of_isDomain hE_ne hr_ne, totalDegree_extK, hE_deg]; omega
        omega
      have hnd : ¬ extK E ∣ extK p.1 := by
        rw [extK_of_rat_mul hp0]
        simp only [p_den, L12, map_mul, map_sub, map_add, MvPolynomial.map_C, MvPolynomial.map_X]
        intro hdvd
        rcases hE_one.1.prime.dvd_or_dvd hdvd with hC | hprod
        · exact hE_one.1.not_isUnit (isUnit_of_dvd_unit hC ((isUnit_iff_ne_zero.mpr hNpK).map MvPolynomial.C))
        · rcases hE_one.1.prime.dvd_or_dvd hprod with h12 | hL
          · rcases hE_one.1.prime.dvd_or_dvd h12 with h1 | h2
            · refine hnd_lin _ ?_ ((MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))) h1
              intro h0; have := congrArg (MvPolynomial.eval ![algebraMap ℚ K x1 + 1, 0]) h0; simp at this
            · refine hnd_lin _ ?_ ((MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))) h2
              intro h0; have := congrArg (MvPolynomial.eval ![algebraMap ℚ K x2 + 1, 0]) h0; simp at this
          · refine hnd_lin _ ?_ ?_ hL
            · intro h0
              have h00 := congrArg (MvPolynomial.eval ![0, 0]) h0
              have h01 := congrArg (MvPolynomial.eval ![0, 1]) h0
              simp at h00 h01
              exact hdK (by linear_combination h01 - h00)
            · have hC0 : ∀ c : K, (MvPolynomial.C c : R).totalDegree = 0 := MvPolynomial.totalDegree_C
              have hdegC : (MvPolynomial.C (algebraMap ℚ K x1) * MvPolynomial.C (algebraMap ℚ K y2) -
                  MvPolynomial.C (algebraMap ℚ K x2) * MvPolynomial.C (algebraMap ℚ K y1) : R).totalDegree ≤ 1 := by
                refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
                · exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [hC0, hC0]; omega)
                · exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [hC0, hC0]; omega)
              refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ hdegC)
              refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
              · exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [hC0, MvPolynomial.totalDegree_X])
              · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
                have hsub : (MvPolynomial.C (algebraMap ℚ K y1) - MvPolynomial.C (algebraMap ℚ K y2) : R).totalDegree ≤ 0 :=
                  (MvPolynomial.totalDegree_sub _ _).trans (max_le (by rw [hC0]) (by rw [hC0]))
                rw [MvPolynomial.totalDegree_X]; omega
      obtain ⟨u0, v0, ha, hb⟩ := exists_K_point_avoiding hE_one.1 hnd
      exact ⟨(u0, v0), by rwa [ev_eq_eval_extK], by rwa [ev_eq_eval_extK]⟩
    have hUw0_nonempty : (U w0 q).Nonempty := by
      rcases hUE_nonempty with ⟨u, hu⟩
      exact ⟨act p u, (hlr u hu).1⟩
    have hiso : iso E w0 p q := ⟨hUE_nonempty, hUw0_nonempty, hlr, hrl⟩
    have hw0_one : one w0 := iso_preserves_one hE_one hw0_absq hiso
    refine ⟨w0, p, q, hw0_one, hw0_deg, hiso, ?_⟩
    exact subcase3b_card hce hcw_pos hNp hNq hdisc hP1_eq hP2_eq hx_eq hrat_E hrat_w0 hp0 hq0

-- Section 3: Puncture a smooth cubic w0 at nonempty nodup B0 via verified PlaneCubicPunctures.

lemma puncture_cubic {w0 : L} {B0 : List (ℚ × ℚ)}
    (hw0_one : one w0) (hw0_deg : (poly w0).totalDegree = 3)
    (hB0_nodup : B0.Nodup) (hB0_mem : ∀ v ∈ B0, v ∈ Z w0) (hB0_ne : B0 ≠ []) :
    ∃ (w : L) (p q : M),
      one w ∧ (∀ u, ¬ bad w u) ∧ (poly w).totalDegree = 3 + B0.length ∧
      iso w0 w p q ∧ (X w0 p).ncard = (X w q).ncard + B0.length := by
  classical
  have hr : CubicPunctureProof.Reg (CubicPunctureProof.rat w0) :=
    (CubicPunctureProof.regRat w0).mpr (not_bad_of_one_deg3 hw0_one hw0_deg)
  obtain ⟨w, ⟨ch⟩⟩ := CubicPunctureProof.existsChart w0 B0 hw0_one.1 hr hw0_deg hB0_mem hB0_nodup hB0_ne
  have hw_absq : absq w := CubicPunctureProof.absOut ch hw0_one.1
  have hw_not_bad : ∀ u, ¬ bad w u :=
    (CubicPunctureProof.regRat w).mp (CubicPunctureProof.regular ch hr)
  have hw_deg : (poly w).totalDegree = 3 + B0.length := ch.deg
  -- Embed univariate polynomials in Q[X] into QP evaluated at an argument arg : QP.
  let evalAt (r : Polynomial ℚ) (arg : QP) : QP := Polynomial.aeval arg r
  have hevalAt : ∀ {F : Type} [CommRing F] [Algebra ℚ F] (r : Polynomial ℚ) (arg : QP) (x y : F),
      MvPolynomial.aeval ![x, y] (evalAt r arg) =
        Polynomial.aeval (MvPolynomial.aeval ![x, y] arg) r := by
    intro F _ _ r arg x y
    exact (Polynomial.aeval_algHom_apply (MvPolynomial.aeval ![x, y]) arg r).symm
  let xs : QP := MvPolynomial.X 0 - MvPolynomial.C ch.a * MvPolynomial.X 1
  let zs : QP := MvPolynomial.X 1 - evalAt ch.p xs
  let hs : QP := evalAt ch.h xs
  let us : QP := evalAt ch.u xs
  obtain ⟨Np, p, hNp, hp0, hp1, hp2⟩ := mkMap_of_QP
    (zs * hs) (xs * zs * hs) (-(hs ^ 2) - us * zs * hs)
  let wx : QP := MvPolynomial.X 1 + evalAt ch.u (MvPolynomial.X 0)
  let hx : QP := evalAt ch.h (MvPolynomial.X 0)
  let px : QP := evalAt ch.p (MvPolynomial.X 0)
  let y_num : QP := -(hx ^ 2) + px * wx * hx
  obtain ⟨Nq, q, hNq, hq0, hq1, hq2⟩ := mkMap_of_QP
    (wx * hx) (MvPolynomial.X 0 * wx * hx + MvPolynomial.C ch.a * y_num) y_num
  have hNpK : algebraMap ℚ K Np ≠ 0 := (map_ne_zero _).mpr hNp.ne'
  have hNqK : algebraMap ℚ K Nq ≠ 0 := (map_ne_zero _).mpr hNq.ne'
  have hmK : algebraMap ℚ K ch.m ≠ 0 := (map_ne_zero _).mpr ch.hm
  have hnK : algebraMap ℚ K ch.n ≠ 0 := (map_ne_zero _).mpr ch.hn
  have hev_w0 : ∀ x y : K, ev w0 (x, y) = 0 ↔
      CubicPunctureProof.leftEq
        (Polynomial.aeval (x - algebraMap ℚ K ch.a * y) ch.j)
        (Polynomial.aeval (x - algebraMap ℚ K ch.a * y) ch.k)
        (Polynomial.aeval (x - algebraMap ℚ K ch.a * y) (CubicPunctureProof.divisor ch.a B0.toFinset))
        (Polynomial.aeval (x - algebraMap ℚ K ch.a * y) ch.h)
        (y - Polynomial.aeval (x - algebraMap ℚ K ch.a * y) ch.p) = 0 := by
    intro x y
    have h := CubicPunctureProof.atInput ch (x - algebraMap ℚ K ch.a * y) y
    have hadd : x - algebraMap ℚ K ch.a * y + algebraMap ℚ K ch.a * y = x := sub_add_cancel _ _
    rw [hadd] at h
    have hrat_eq : MvPolynomial.aeval ![x, y] (CubicPunctureProof.rat w0) = ev w0 (x, y) := by
      have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K := Subsingleton.elim _ _
      rw [ev_eq_eval_extK, MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
      change MvPolynomial.eval ![x, y] (MvPolynomial.map (algebraMap ℚ K) (rat w0)) = _
      unfold extK rat; rw [MvPolynomial.map_map, hcomp]
    rw [hrat_eq] at h
    rw [← h, mul_eq_zero, or_iff_right hmK]
  have hev_w : ∀ x t : K, ev w (x, t) = 0 ↔
      CubicPunctureProof.rightEq
        (Polynomial.aeval x ch.j) (Polynomial.aeval x ch.k)
        (Polynomial.aeval x (CubicPunctureProof.divisor ch.a B0.toFinset))
        (Polynomial.aeval x ch.h) (t + Polynomial.aeval x ch.u) = 0 := by
    intro x t
    have h := CubicPunctureProof.atOutput ch x t
    have hrat_eq : MvPolynomial.aeval ![x, t] (CubicPunctureProof.rat w) = ev w (x, t) := by
      have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K := Subsingleton.elim _ _
      rw [ev_eq_eval_extK, MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
      change MvPolynomial.eval ![x, t] (MvPolynomial.map (algebraMap ℚ K) (rat w)) = _
      unfold extK rat; rw [MvPolynomial.map_map, hcomp]
    rw [hrat_eq] at h
    rw [h, mul_eq_zero, or_iff_right hnK]
  have hp1_iff : ∀ u : K × K, ev p.1 u = 0 ↔
      let x := u.1 - algebraMap ℚ K ch.a * u.2
      u.2 - Polynomial.aeval x ch.p = 0 ∨ Polynomial.aeval x ch.h = 0 := by
    intro u
    rw [ev_of_rat_mul hp0, mul_eq_zero, or_iff_right hNpK]
    simp only [zs, hs, xs, map_mul, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, hevalAt, mul_eq_zero]
  have hq1_iff : ∀ v : K × K, ev q.1 v = 0 ↔
      v.2 + Polynomial.aeval v.1 ch.u = 0 ∨ Polynomial.aeval v.1 ch.h = 0 := by
    intro v
    rw [ev_of_rat_mul hq0, mul_eq_zero, or_iff_right hNqK]
    simp only [wx, hx, map_mul, map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, hevalAt, mul_eq_zero]
  have hact_p : ∀ u : K × K,
      let x := u.1 - algebraMap ℚ K ch.a * u.2
      let z := u.2 - Polynomial.aeval x ch.p
      let hv := Polynomial.aeval x ch.h
      z ≠ 0 → hv ≠ 0 →
      act p u = (x, -hv / z - Polynomial.aeval x ch.u) := by
    intro u x z hv hz hhv
    unfold act
    rw [ev_of_rat_mul hp0, ev_of_rat_mul hp1, ev_of_rat_mul hp2]
    simp only [zs, hs, us, xs, map_mul, map_sub, map_neg, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one, hevalAt]
    change (algebraMap ℚ K Np * (x * z * hv) / (algebraMap ℚ K Np * (z * hv)),
      algebraMap ℚ K Np * (-(hv ^ 2) - Polynomial.aeval x ch.u * z * hv) / (algebraMap ℚ K Np * (z * hv))) = _
    ext <;> dsimp only <;> field_simp [hNpK, hz, hhv] <;> ring
  have hact_q : ∀ v : K × K,
      let wt := v.2 + Polynomial.aeval v.1 ch.u
      let hv := Polynomial.aeval v.1 ch.h
      wt ≠ 0 → hv ≠ 0 →
      let y := -hv / wt + Polynomial.aeval v.1 ch.p
      act q v = (v.1 + algebraMap ℚ K ch.a * y, y) := by
    intro v wt hv hwt hhv y
    unfold act
    rw [ev_of_rat_mul hq0, ev_of_rat_mul hq1, ev_of_rat_mul hq2]
    simp only [wx, hx, px, y_num, map_mul, map_add, map_neg, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one, hevalAt]
    change (algebraMap ℚ K Nq * (v.1 * wt * hv + algebraMap ℚ K ch.a * (-(hv ^ 2) + Polynomial.aeval v.1 ch.p * wt * hv)) /
        (algebraMap ℚ K Nq * (wt * hv)),
      algebraMap ℚ K Nq * (-(hv ^ 2) + Polynomial.aeval v.1 ch.p * wt * hv) / (algebraMap ℚ K Nq * (wt * hv))) = _
    ext <;> dsimp only [y] <;> field_simp [hNqK, hwt, hhv] <;> ring
  have hlr : ∀ u ∈ U w0 p, act p u ∈ U w q ∧ act q (act p u) = u := by
    intro u ⟨hu0, hup1⟩
    rw [ne_eq, hp1_iff] at hup1; dsimp only at hup1; push Not at hup1
    obtain ⟨hz, hhv⟩ := hup1
    let x := u.1 - algebraMap ℚ K ch.a * u.2
    let z := u.2 - Polynomial.aeval x ch.p
    let hv := Polynomial.aeval x ch.h
    have hz' : z ≠ 0 := hz
    have hhv' : hv ≠ 0 := hhv
    let t := -hv / z - Polynomial.aeval x ch.u
    have hwt : t + Polynomial.aeval x ch.u = -hv / z := by dsimp [t]; ring
    have hwt_ne : t + Polynomial.aeval x ch.u ≠ 0 := by
      rw [hwt]; exact div_ne_zero (neg_ne_zero.mpr hhv') hz'
    have hzw : z * (t + Polynomial.aeval x ch.u) = -hv := by rw [hwt]; field_simp [hz']
    rw [hact_p u hz hhv]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hev_w]
      exact (CubicPunctureProof.relEq _ _ _ _ _ _ hzw (isUnit_iff_ne_zero.mpr hwt_ne)
        (isUnit_iff_ne_zero.mpr hhv')).mp ((hev_w0 u.1 u.2).mp hu0)
    · rw [ne_eq, hq1_iff]; push Not; exact ⟨hwt_ne, hhv'⟩
    · rw [hact_q (x, t) hwt_ne hhv']
      have hy_eq : -hv / (t + Polynomial.aeval x ch.u) + Polynomial.aeval x ch.p = u.2 := by
        rw [hwt]; field_simp [hz', hhv']; dsimp only [z]; ring
      ext <;> dsimp only
      · rw [hy_eq]; dsimp [x]; ring
      · exact hy_eq
  have hrl : ∀ v ∈ U w q, act q v ∈ U w0 p ∧ act p (act q v) = v := by
    intro v ⟨hv0, hvq1⟩
    rw [ne_eq, hq1_iff] at hvq1; push Not at hvq1
    obtain ⟨hwt, hhv⟩ := hvq1
    let wt := v.2 + Polynomial.aeval v.1 ch.u
    let hv := Polynomial.aeval v.1 ch.h
    have hwt' : wt ≠ 0 := hwt
    have hhv' : hv ≠ 0 := hhv
    let y := -hv / wt + Polynomial.aeval v.1 ch.p
    let X0 := v.1 + algebraMap ℚ K ch.a * y
    have hX_sub : X0 - algebraMap ℚ K ch.a * y = v.1 := by dsimp [X0]; ring
    have hz_eq : y - Polynomial.aeval v.1 ch.p = -hv / wt := by dsimp [y]; ring
    have hz_ne : y - Polynomial.aeval v.1 ch.p ≠ 0 := by
      rw [hz_eq]; exact div_ne_zero (neg_ne_zero.mpr hhv') hwt'
    have hzw : (y - Polynomial.aeval v.1 ch.p) * wt = -hv := by rw [hz_eq]; field_simp [hwt']
    rw [hact_q v hwt hhv]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hev_w0, hX_sub]
      exact (CubicPunctureProof.relEq _ _ _ _ _ _ hzw (isUnit_iff_ne_zero.mpr hwt')
        (isUnit_iff_ne_zero.mpr hhv')).mpr ((hev_w v.1 v.2).mp hv0)
    · rw [ne_eq, hp1_iff]; dsimp only; rw [hX_sub]; push Not; exact ⟨hz_ne, hhv⟩
    · have hact_eq := hact_p (X0, y) (by dsimp only; rw [hX_sub]; exact hz_ne)
        (by dsimp only; rw [hX_sub]; exact hhv)
      rw [hact_eq]
      ext <;> dsimp only
      · exact hX_sub
      · rw [hX_sub, hz_eq]
        change -hv / (-hv / wt) - Polynomial.aeval v.1 ch.u = v.2
        field_simp [hwt', hhv']; dsimp only [wt]; ring
  have hUw_nonempty : (U w q).Nonempty := by
    -- Pick a K-point on w avoiding q.1 by checking extK w does not divide extK q.1.
    -- In K[X][Y], extK w has Y-degree 3 (leading coeff = n * d != 0), while wx has Y-deg 1 and hx has Y-deg 0!
    have hnd : ¬ extK w ∣ extK q.1 := by
      have hw_ydeg : (bvK.symm (extK w)).natDegree = 3 := by
        have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K := Subsingleton.elim _ _
        have hext_w : extK w = MvPolynomial.map (algebraMap ℚ K) (CubicPunctureProof.rat w) := by
          unfold extK CubicPunctureProof.rat; rw [MvPolynomial.map_map, hcomp]; rfl
        rw [hext_w, ch.tgt, map_mul, MvPolynomial.map_C]
        have hout := CubicPunctureProof.toOutput ch.j ch.k
          (CubicPunctureProof.divisor ch.a B0.toFinset) ch.h ch.u
        rw [← hout, CubicPunctureProof.changeBase, CubicPunctureProof.changeTaylor]
        have hC : MvPolynomial.C (algebraMap ℚ K ch.n) = bvK (Polynomial.C (Polynomial.C (algebraMap ℚ K ch.n))) := by
          simp
        rw [hC, ← map_mul, bvK.symm_apply_apply]
        have hdeg_cub : ((CubicPunctureProof.cub (CubicPunctureProof.divisor ch.a B0.toFinset)
            (-ch.k) (ch.j * ch.h) (-(ch.h ^ 2))).map CubicPunctureProof.extQ).natDegree = 3 := by
          rw [CubicPunctureProof.cubMap]
          exact Polynomial.natDegree_cubic
            ((map_ne_zero_iff _ CubicPunctureProof.extInject).mpr (CubicPunctureProof.divNZ _ _))
        have hdeg_tay : (Polynomial.taylorEquiv (CubicPunctureProof.extQ ch.u)
            ((CubicPunctureProof.cub (CubicPunctureProof.divisor ch.a B0.toFinset)
              (-ch.k) (ch.j * ch.h) (-(ch.h ^ 2))).map CubicPunctureProof.extQ)).natDegree = 3 := by
          change (Polynomial.taylor _ _).natDegree = 3
          rw [Polynomial.natDegree_taylor, hdeg_cub]
        have hC_ne : Polynomial.C (algebraMap ℚ K ch.n) ≠ (0 : Polynomial K) :=
          Polynomial.C_ne_zero.mpr hnK
        rw [Polynomial.natDegree_C_mul hC_ne, hdeg_tay]
      have hne_wx : MvPolynomial.map (algebraMap ℚ K) wx ≠ 0 := by
        intro h0
        have := congrArg (MvPolynomial.eval ![(0 : K), 1 - Polynomial.aeval (0 : K) ch.u]) h0
        rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at this
        simp only [wx, map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          hevalAt, map_zero] at this
        have h1 : (1 : K) = 0 := by linear_combination this
        exact one_ne_zero h1
      have hne_hx : MvPolynomial.map (algebraMap ℚ K) hx ≠ 0 := by
        intro h0
        have := congrArg (MvPolynomial.eval ![(0 : K), 0]) h0
        have h0' : Polynomial.aeval (0 : K) ch.h = 0 := by
          have h1 : MvPolynomial.eval ![(0 : K), 0] (MvPolynomial.map (algebraMap ℚ K) hx) =
              MvPolynomial.aeval ![(0 : K), 0] hx := by rw [MvPolynomial.eval_map]; rfl
          rw [h1, hevalAt] at this
          simpa using this
        have hq0 : ch.h.eval 0 = 0 := by
          have h0'' : algebraMap ℚ K (ch.h.eval 0) = 0 := by
            have h1 := Polynomial.aeval_algebraMap_apply K (0 : ℚ) ch.h
            rw [map_zero] at h1
            have h2 : Polynomial.aeval (0 : ℚ) ch.h = ch.h.eval 0 := by
              rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
            rw [h2] at h1
            rw [← h1]; exact h0'
          exact (map_eq_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mp h0''
        exact ch.free 0 hq0
      have hevalAt_X0 : ∀ r : Polynomial ℚ,
          MvPolynomial.map (algebraMap ℚ K) (evalAt r (MvPolynomial.X 0)) =
          bvK (Polynomial.C (r.map (algebraMap ℚ K))) := by
        intro r
        induction r using Polynomial.induction_on' with
        | add r1 r2 h1 h2 =>
          simp only [evalAt, Polynomial.map_add, map_add] at h1 h2 ⊢; rw [h1, h2]
        | monomial n c =>
          simp only [evalAt, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul,
            Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, map_mul, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq,
            MvPolynomial.map_C, MvPolynomial.map_X,
            Polynomial.Bivariate.equivMvPolynomial_C_X, Polynomial.Bivariate.equivMvPolynomial_C_C]
      have hwx_ydeg : (bvK.symm (MvPolynomial.map (algebraMap ℚ K) wx)).natDegree ≤ 1 := by
        have heq : MvPolynomial.map (algebraMap ℚ K) wx =
            bvK (Polynomial.X + Polynomial.C (ch.u.map (algebraMap ℚ K))) := by
          rw [show wx = MvPolynomial.X 1 + evalAt ch.u (MvPolynomial.X 0) from rfl,
            map_add, MvPolynomial.map_X, hevalAt_X0, map_add,
            Polynomial.Bivariate.equivMvPolynomial_X]
        rw [heq, bvK.symm_apply_apply]
        exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
      have hhx_ydeg : (bvK.symm (MvPolynomial.map (algebraMap ℚ K) hx)).natDegree = 0 := by
        have heq : MvPolynomial.map (algebraMap ℚ K) hx =
            bvK (Polynomial.C (ch.h.map (algebraMap ℚ K))) := hevalAt_X0 ch.h
        rw [heq, bvK.symm_apply_apply, Polynomial.natDegree_C]
      have hw_ydeg' : (bvK.symm (MvPolynomial.map (Int.castRingHom K) (poly w))).natDegree = 3 := hw_ydeg
      rw [extK_of_rat_mul hq0, map_mul]
      intro hdvd
      rcases hw_absq.prime.dvd_or_dvd hdvd with hC | hwh
      · exact hw_absq.not_isUnit (isUnit_of_dvd_unit hC ((isUnit_iff_ne_zero.mpr hNqK).map MvPolynomial.C))
      · rcases hw_absq.prime.dvd_or_dvd hwh with h1 | h2
        · rcases h1 with ⟨r, hr⟩
          have hr_ne : r ≠ 0 := fun h0 => hne_wx (by rw [hr, h0, mul_zero])
          have hmul := congrArg (fun P => (bvK.symm P).natDegree) hr
          rw [map_mul, Polynomial.natDegree_mul
            ((map_ne_zero_iff bvK.symm bvK.symm.injective).mpr hw_absq.ne_zero)
            ((map_ne_zero_iff bvK.symm bvK.symm.injective).mpr hr_ne), hw_ydeg'] at hmul
          omega
        · rcases h2 with ⟨r, hr⟩
          have hr_ne : r ≠ 0 := fun h0 => hne_hx (by rw [hr, h0, mul_zero])
          have hmul := congrArg (fun P => (bvK.symm P).natDegree) hr
          rw [map_mul, Polynomial.natDegree_mul
            ((map_ne_zero_iff bvK.symm bvK.symm.injective).mpr hw_absq.ne_zero)
            ((map_ne_zero_iff bvK.symm bvK.symm.injective).mpr hr_ne), hw_ydeg', hhx_ydeg] at hmul
          omega
    obtain ⟨a, b, ha, hb⟩ := exists_K_point_avoiding hw_absq hnd
    exact ⟨(a, b), by rwa [ev_eq_eval_extK], by rwa [ev_eq_eval_extK]⟩
  have hUw0_nonempty : (U w0 p).Nonempty := by
    rcases hUw_nonempty with ⟨v, hv⟩
    exact ⟨act q v, (hrl v hv).1⟩
  have hiso : iso w0 w p q := ⟨hUw0_nonempty, hUw_nonempty, hlr, hrl⟩
  have hw_one : one w := iso_preserves_one hw0_one hw_absq hiso
  -- X w0 p = B0 and X w q = empty!
  have hXp_eq : X w0 p = {v : ℚ × ℚ | v ∈ B0} := by
    ext ⟨X0, Y0⟩
    simp only [X, Z, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hmem, hp0'⟩
      change evQ p.1 (X0, Y0) = 0 at hp0'
      rw [evQ_of_rat_mul hp0, mul_eq_zero, or_iff_right hNp.ne'] at hp0'
      have hev_evalAt : ∀ (r : Polynomial ℚ) (arg : QP),
          MvPolynomial.eval ![X0, Y0] (evalAt r arg) = r.eval (MvPolynomial.eval ![X0, Y0] arg) := by
        intro r arg
        have h := hevalAt (F := ℚ) r arg X0 Y0
        simpa only [MvPolynomial.aeval_def, Polynomial.aeval_def, Algebra.algebraMap_self,
          MvPolynomial.eval₂_id, Polynomial.eval₂_id] using h
      simp only [zs, hs, map_mul, map_sub, MvPolynomial.eval_X, Matrix.cons_val_one,
        Matrix.cons_val_zero, hev_evalAt, mul_eq_zero] at hp0'
      have hxs : MvPolynomial.eval ![X0, Y0] xs = X0 - ch.a * Y0 := by simp [xs]
      rw [hxs] at hp0'
      have hz0 : Y0 - ch.p.eval (X0 - ch.a * Y0) = 0 := hp0'.resolve_right (ch.free _)
      have hmem' : (X0 - ch.a * Y0 + ch.a * Y0, Y0) ∈ CubicPunctureProof.Z w0 := by
        rw [sub_add_cancel]; exact hmem
      have hdel := (CubicPunctureProof.deleted ch (X0 - ch.a * Y0) Y0 hmem').mpr hz0
      rwa [sub_add_cancel] at hdel
    · intro hB
      have hmem : (X0, Y0) ∈ Z w0 := hB0_mem (X0, Y0) hB
      refine ⟨hmem, ?_⟩
      change evQ p.1 (X0, Y0) = 0
      rw [evQ_of_rat_mul hp0, mul_eq_zero, or_iff_right hNp.ne']
      have hev_evalAt : ∀ (r : Polynomial ℚ) (arg : QP),
          MvPolynomial.eval ![X0, Y0] (evalAt r arg) = r.eval (MvPolynomial.eval ![X0, Y0] arg) := by
        intro r arg
        have h := hevalAt (F := ℚ) r arg X0 Y0
        simpa only [MvPolynomial.aeval_def, Polynomial.aeval_def, Algebra.algebraMap_self,
          MvPolynomial.eval₂_id, Polynomial.eval₂_id] using h
      simp only [zs, hs, map_mul, map_sub, MvPolynomial.eval_X, Matrix.cons_val_one,
        Matrix.cons_val_zero, hev_evalAt, mul_eq_zero]
      have hxs : MvPolynomial.eval ![X0, Y0] xs = X0 - ch.a * Y0 := by simp [xs]
      rw [hxs]
      left
      have hmem' : (X0 - ch.a * Y0 + ch.a * Y0, Y0) ∈ CubicPunctureProof.Z w0 := by
        rw [sub_add_cancel]; exact hmem
      have hB' : (X0 - ch.a * Y0 + ch.a * Y0, Y0) ∈ B0 := by rwa [sub_add_cancel]
      exact (CubicPunctureProof.deleted ch (X0 - ch.a * Y0) Y0 hmem').mp hB'
  have hXq_eq : X w q = ∅ := by
    ext ⟨x, t⟩
    simp only [X, Z, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hmem hq0'
    change evQ q.1 (x, t) = 0 at hq0'
    rw [evQ_of_rat_mul hq0, mul_eq_zero, or_iff_right hNq.ne'] at hq0'
    have hev_evalAt : ∀ (r : Polynomial ℚ) (arg : QP),
        MvPolynomial.eval ![x, t] (evalAt r arg) = r.eval (MvPolynomial.eval ![x, t] arg) := by
      intro r arg
      have h := hevalAt (F := ℚ) r arg x t
      simpa only [MvPolynomial.aeval_def, Polynomial.aeval_def, Algebra.algebraMap_self,
        MvPolynomial.eval₂_id, Polynomial.eval₂_id] using h
    simp only [wx, hx, map_mul, map_add, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, hev_evalAt, mul_eq_zero] at hq0'
    rcases hq0' with h1 | h2
    · exact CubicPunctureProof.wNZ ch x t hmem h1
    · exact ch.free x h2
  have hB0_card : ({v : ℚ × ℚ | v ∈ B0}).ncard = B0.length := by
    have hset : {v : ℚ × ℚ | v ∈ B0} = (B0.toFinset : Set (ℚ × ℚ)) := by ext v; simp
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hB0_nodup]
  refine ⟨w, p, q, hw_one, hw_not_bad, hw_deg, hiso, ?_⟩
  rw [hXp_eq, hXq_eq, Set.ncard_empty, zero_add, hB0_card]

end Conjectures.CenterManuscripts.MpeFromWV1
