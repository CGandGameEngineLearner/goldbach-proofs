import Mathlib
import Conjectures.CenterManuscripts.ModelPaddedExistence.Core
import Conjectures.CenterManuscripts.PointedBirationalGeneric
import Conjectures.CenterManuscripts.PointedChartEncode

/-!
`ModelOpenExistence/PointedModel.lean`:
1. `totalDegree_ge_three_of_one`: every genus-one plane curve `one l` has `3 ≤ (poly l).totalDegree`.
2. `pointed_to_short_weierstrass`: given `one l`, `∀ u, ¬ bad l u`, and a rational point `u₀ ∈ Z l`,
   constructs a birational isomorphism `iso l E p q` to a short Weierstrass elliptic curve
   `E : y² = x³ + a x + b` (`4 a³ + 27 b² ≠ 0`) together with the sharp rational-place bounds
   `(X l p).ncard ≤ (X E q).ncard + 1` and `(X E q).ncard + 1 ≤ (X l p).ncard + (poly l).totalDegree`.
-/

noncomputable section

namespace Conjectures.CenterManuscripts.ModelOpenExistencePointed

open Conjectures.CenterManuscripts.ModelPaddedExistenceCore
open MvPolynomial

private lemma algHom_aeval {k S₁ S₂ : Type*} [CommSemiring k] [CommSemiring S₁] [CommSemiring S₂]
    [Algebra k S₁] [Algebra k S₂] {σ : Type*} (f : S₁ →ₐ[k] S₂) (g : σ → S₁)
    (p : MvPolynomial σ k) : f (aeval g p) = aeval (f ∘ g) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-! ### Section 1: Degree lower bound `3 ≤ (poly l).totalDegree` for `one l` -/

private lemma ratFunc_param_of_linear {f : R} (hf_irred : Irreducible f)
    (hf_deg : f.totalDegree = 1) :
    ∃ x y : RatFunc K, MvPolynomial.aeval ![x, y] f = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y) := by
  let a0 := f.coeff 0
  let a1 := f.coeff (Finsupp.single 0 1)
  let a2 := f.coeff (Finsupp.single 1 1)
  have hf_eq : f = C a0 + C a1 * X 0 + C a2 * X 1 := by
    ext m
    by_cases hm : m.degree ≤ 1
    · have hm' : m 0 + m 1 ≤ 1 := by rwa [fin2_finsupp_degree] at hm
      have hcases : m = 0 ∨ m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 := by
        have h0 : m 0 = 0 ∨ m 0 = 1 := by omega
        rcases h0 with h0 | h0
        · have h1 : m 1 = 0 ∨ m 1 = 1 := by omega
          rcases h1 with h1 | h1
          · left; exact fin2_finsupp_eq m |>.trans (by simp [h0, h1])
          · right; right; exact fin2_finsupp_eq m |>.trans (by simp [h0, h1])
        · have h1 : m 1 = 0 := by omega
          right; left; exact fin2_finsupp_eq m |>.trans (by simp [h0, h1])
      have h01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro h; simpa using congrArg (fun g => g 0) h
      have h02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
        intro h; simpa using congrArg (fun g => g 1) h
      have h12 : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
        intro h; simpa using congrArg (fun g => g 0) h
      rcases hcases with rfl | rfl | rfl <;>
        simp [a0, a1, a2, coeff_C, coeff_C_mul, coeff_X, h01, h02, h12, h01.symm, h02.symm, h12.symm]
    · push_neg at hm
      have h0 : f.coeff m = 0 := by
        by_contra hne
        have hle := le_totalDegree (mem_support_iff.mpr hne)
        rw [fin2_finsupp_sum] at hle
        rw [fin2_finsupp_degree] at hm
        omega
      have hm0 : m ≠ 0 := by intro h; subst h; simp at hm
      have hm1 : m ≠ Finsupp.single 0 1 := by
        intro h; subst h; simp [fin2_finsupp_degree] at hm
      have hm2 : m ≠ Finsupp.single 1 1 := by
        intro h; subst h; simp [fin2_finsupp_degree] at hm
      simp [h0, coeff_C, coeff_C_mul, coeff_X', hm0, hm1, hm2, Ne.symm hm0, Ne.symm hm1, Ne.symm hm2]
  have hne : a1 ≠ 0 ∨ a2 ≠ 0 := by
    by_contra h; push_neg at h
    rcases h with ⟨h1, h2⟩
    rw [h1, h2, map_zero, zero_mul, add_zero, zero_mul, add_zero] at hf_eq
    have hd : f.totalDegree = 0 := by rw [hf_eq]; exact totalDegree_C a0
    omega
  rcases hne with h1 | h2
  · refine ⟨-(RatFunc.C a0 + RatFunc.C a2 * RatFunc.X) / RatFunc.C a1, RatFunc.X, ?_, ?_⟩
    · have hC1 : (RatFunc.C a1 : RatFunc K) ≠ 0 := by
        rw [← RatFunc.algebraMap_eq_C]; exact (map_ne_zero _).mpr h1
      rw [hf_eq]
      simp only [map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      change RatFunc.C a0 + RatFunc.C a1 * (-(RatFunc.C a0 + RatFunc.C a2 * RatFunc.X) / RatFunc.C a1) +
        RatFunc.C a2 * RatFunc.X = 0
      field_simp [hC1]
      ring
    · exact fun h => ratFunc_X_not_isAlgebraic h.2
  · refine ⟨RatFunc.X, -(RatFunc.C a0 + RatFunc.C a1 * RatFunc.X) / RatFunc.C a2, ?_, ?_⟩
    · have hC2 : (RatFunc.C a2 : RatFunc K) ≠ 0 := by
        rw [← RatFunc.algebraMap_eq_C]; exact (map_ne_zero _).mpr h2
      rw [hf_eq]
      simp only [map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      change RatFunc.C a0 + RatFunc.C a1 * RatFunc.X +
        RatFunc.C a2 * (-(RatFunc.C a0 + RatFunc.C a1 * RatFunc.X) / RatFunc.C a2) = 0
      field_simp [hC2]
      ring
    · exact fun h => ratFunc_X_not_isAlgebraic h.1

private lemma ratFunc_param_of_quadratic {f : R} (hf_irred : Irreducible f)
    (hf_deg : f.totalDegree = 2) :
    ∃ x y : RatFunc K, MvPolynomial.aeval ![x, y] f = 0 ∧ ¬ (IsAlgebraic K x ∧ IsAlgebraic K y) := by
  -- Pick a K-point (x0, y0) on f = 0 (K is algebraically closed and f is nonconstant).
  have h1 : ¬ f ∣ (1 : R) := fun h => hf_irred.not_isUnit (isUnit_of_dvd_one h)
  obtain ⟨u1, u2, hu, _⟩ := exists_K_point_avoiding hf_irred h1
  let u : K × K := (u1, u2)
  -- Shift f to the origin: g(X, Y) = f(X + u.1, Y + u.2), vanishing at (0, 0).
  let shift : R →ₐ[K] R := aeval ![X 0 + C u.1, X 1 + C u.2]
  let g : R := shift f
  have hg_zero : eval ![0, 0] g = 0 := by
    have h1 : aeval ![(0 : K), 0] (shift f) = aeval (aeval ![(0 : K), 0] ∘ ![X 0 + C u.1, X 1 + C u.2]) f :=
      algHom_aeval (aeval ![(0 : K), 0]) ![X 0 + C u.1, X 1 + C u.2] f
    have hev : (aeval ![(0 : K), 0] : R →ₐ[K] K) ∘ ![X 0 + C u.1, X 1 + C u.2] = ![u1, u2] := by
      funext i; fin_cases i <;> simp [u]
    rw [hev] at h1
    change aeval ![(0 : K), 0] (shift f) = 0
    rw [h1]
    exact hu
  have hg_deg_le : g.totalDegree ≤ 2 := by
    have hle := totalDegree_aeval_le_of_deg_le_one (g := ![X 0 + C u.1, X 1 + C u.2]) (by
      intro i; fin_cases i
      · exact (totalDegree_add _ _).trans (max_le (by simp) (by simp))
      · exact (totalDegree_add _ _).trans (max_le (by simp) (by simp))) f
    exact hle.trans hf_deg.le
  let c10 := g.coeff (Finsupp.single 0 1)
  let c01 := g.coeff (Finsupp.single 1 1)
  let c20 := g.coeff (Finsupp.single 0 2)
  let c11 := g.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  let c02 := g.coeff (Finsupp.single 1 2)
  have hg_c0 : g.coeff 0 = 0 := by
    rw [← hg_zero, eval_eq']
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb
      have hpos : 0 < b 0 ∨ 0 < b 1 := by
        by_contra h; push_neg at h
        exact hb (fin2_finsupp_eq b |>.trans (by simp [Nat.le_zero.mp h.1, Nat.le_zero.mp h.2]))
      rcases hpos with h0 | h1
      · have : (0 : K) ^ b 0 = 0 := zero_pow (Nat.ne_of_gt h0)
        simp [Finsupp.prod_fintype, Fin.prod_univ_two, this]
      · have : (0 : K) ^ b 1 = 0 := zero_pow (Nat.ne_of_gt h1)
        simp [Finsupp.prod_fintype, Fin.prod_univ_two, this]
    · intro h; simp [notMem_support_iff.mp h]
  have hX01 : ∀ m, (X 0 * X 1 : R).coeff m =
      if Finsupp.single 0 1 + Finsupp.single 1 1 = m then 1 else 0 := by
    intro m
    rw [show (X 0 : R) = monomial (Finsupp.single 0 1) 1 from rfl,
      show (X 1 : R) = monomial (Finsupp.single 1 1) 1 from rfl,
      monomial_mul, one_mul, coeff_monomial]
  have hg_eq : g = C c10 * X 0 + C c01 * X 1 +
      C c20 * X 0 ^ 2 + C c11 * (X 0 * X 1) + C c02 * X 1 ^ 2 := by
    ext m
    have hcoeff_rhs : (C c10 * X 0 + C c01 * X 1 +
        C c20 * X 0 ^ 2 + C c11 * (X 0 * X 1) + C c02 * X 1 ^ 2 : R).coeff m =
        c10 * (if Finsupp.single 0 1 = m then 1 else 0) +
        c01 * (if Finsupp.single 1 1 = m then 1 else 0) +
        c20 * (if Finsupp.single 0 2 = m then 1 else 0) +
        c11 * (if Finsupp.single 0 1 + Finsupp.single 1 1 = m then 1 else 0) +
        c02 * (if Finsupp.single 1 2 = m then 1 else 0) := by
      simp only [MvPolynomial.coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, hX01]
    rw [hcoeff_rhs]
    have hne_pair : ∀ a b c d : ℕ, (a ≠ c ∨ b ≠ d) →
        (Finsupp.single 0 a + Finsupp.single 1 b : Fin 2 →₀ ℕ) ≠
        Finsupp.single 0 c + Finsupp.single 1 d := by
      intro a b c d h heq
      rcases h with h | h
      · exact h (by simpa using congrArg (fun p => p 0) heq)
      · exact h (by simpa using congrArg (fun p => p 1) heq)
    by_cases hm : m 0 + m 1 ≤ 2
    · have h0 : m 0 = 0 ∨ m 0 = 1 ∨ m 0 = 2 := by omega
      have h1 : m 1 = 0 ∨ m 1 = 1 ∨ m 1 = 2 := by omega
      rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1
      · have hm0 : m = 0 := (fin2_finsupp_eq m).trans (by simp [h0, h1])
        subst hm0
        simp [hg_c0, Finsupp.ext_iff, Fin.forall_fin_two]
      · have hm0 : m = Finsupp.single 1 1 := (fin2_finsupp_eq m).trans (by simp [h0, h1])
        subst hm0
        simp [c01, Finsupp.ext_iff, Fin.forall_fin_two]
      · have hm0 : m = Finsupp.single 1 2 := (fin2_finsupp_eq m).trans (by simp [h0, h1])
        subst hm0
        simp [c02, Finsupp.ext_iff, Fin.forall_fin_two]
      · have hm0 : m = Finsupp.single 0 1 := (fin2_finsupp_eq m).trans (by simp [h0, h1])
        subst hm0
        simp [c10, Finsupp.ext_iff, Fin.forall_fin_two]
      · have hm0 : m = Finsupp.single 0 1 + Finsupp.single 1 1 :=
          (fin2_finsupp_eq m).trans (by simp [h0, h1])
        subst hm0
        simp [c11, Finsupp.ext_iff, Fin.forall_fin_two]
      · omega
      · have hm0 : m = Finsupp.single 0 2 := (fin2_finsupp_eq m).trans (by simp [h0, h1])
        subst hm0
        simp [c20, Finsupp.ext_iff, Fin.forall_fin_two]
      · omega
      · omega
    · push Not at hm
      have hgm : g.coeff m = 0 := by
        by_contra hne
        have hle := le_totalDegree (mem_support_iff.mpr hne)
        rw [fin2_finsupp_sum] at hle
        omega
      have hne1 : Finsupp.single 0 1 ≠ m := by intro h; subst h; simp at hm
      have hne2 : Finsupp.single 1 1 ≠ m := by intro h; subst h; simp at hm
      have hne3 : Finsupp.single 0 2 ≠ m := by intro h; subst h; simp at hm
      have hne4 : Finsupp.single 0 1 + Finsupp.single 1 1 ≠ m := by intro h; subst h; simp at hm
      have hne5 : Finsupp.single 1 2 ≠ m := by intro h; subst h; simp at hm
      simp [hgm, hne1, hne2, hne3, hne4, hne5]
  -- If g had no linear part, g would be a homogeneous quadratic, hence reducible over alg. closed K.
  have hlin : c10 ≠ 0 ∨ c01 ≠ 0 := by
    by_contra h; push Not at h
    rcases h with ⟨h10, h01⟩
    rw [h10, h01] at hg_eq
    simp only [map_zero, zero_mul, zero_add] at hg_eq
    have hg_irred : Irreducible g := by
      let back : R →ₐ[K] R := aeval ![X 0 - C u.1, X 1 - C u.2]
      let e : R ≃ₐ[K] R := AlgEquiv.ofAlgHom shift back
        (by ext i; fin_cases i <;> simp [shift, back])
        (by ext i; fin_cases i <;> simp [shift, back])
      exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr hf_irred
    have hhom_red : ¬ Irreducible (C c20 * X 0 ^ 2 + C c11 * (X 0 * X 1) + C c02 * X 1 ^ 2 : R) := by
      by_cases hc20 : c20 = 0
      · rw [hc20, map_zero, zero_mul, zero_add]
        have hfac : (C c11 * (X 0 * X 1) + C c02 * X 1 ^ 2 : R) = (C c11 * X 0 + C c02 * X 1) * X 1 := by
          ring
        rw [hfac]
        intro hi
        rcases hi.isUnit_or_isUnit rfl with hu1 | hu2
        · have h0 := hu1.map (eval ![(0 : K), (0 : K)])
          simp at h0
        · have h0 := hu2.map (eval ![(0 : K), (0 : K)])
          simp at h0
      · let Q : Polynomial K := Polynomial.C c20 * Polynomial.X ^ 2 +
            Polynomial.C c11 * Polynomial.X + Polynomial.C c02
        have hQdeg : Q.degree ≠ 0 := by
          have hnd : Q.natDegree = 2 := by
            apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
            · exact (Polynomial.natDegree_add_le _ _).trans (max_le
                ((Polynomial.natDegree_add_le _ _).trans (max_le
                  ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
                  ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
                (by simp))
            · simp [Q, hc20]
          rw [Polynomial.degree_eq_natDegree (by intro h; simp [h] at hnd), hnd]
          decide
        obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Q hQdeg
        rw [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X] at hr
        have hfac : (C c20 * X 0 ^ 2 + C c11 * (X 0 * X 1) + C c02 * X 1 ^ 2 : R) =
            (X 0 - C r * X 1) * (C c20 * X 0 + C (c20 * r + c11) * X 1) := by
          have hrem : c02 = -(c20 * r ^ 2 + c11 * r) := by linear_combination hr
          rw [hrem]
          simp only [map_neg, map_add, map_mul, map_pow]
          ring
        rw [hfac]
        intro hi
        rcases hi.isUnit_or_isUnit rfl with hu1 | hu2
        · have h0 := hu1.map (eval ![(0 : K), (0 : K)])
          simp at h0
        · have h0 := hu2.map (eval ![(0 : K), (0 : K)])
          simp at h0
    rw [hg_eq] at hg_irred
    exact hhom_red hg_irred
  -- Now parametrize g(X, Y) = 0 by lines through (0, 0): Y = t * X (or X = t * Y).
  have hquad : c20 ≠ 0 ∨ c11 ≠ 0 ∨ c02 ≠ 0 := by
    by_contra h; push Not at h
    rcases h with ⟨h20, h11, h02⟩
    rw [h20, h11, h02] at hg_eq
    simp only [map_zero, zero_mul, add_zero] at hg_eq
    have hle : f.totalDegree ≤ 1 := by
      let back : R →ₐ[K] R := aeval ![X 0 - C u.1, X 1 - C u.2]
      have hback : back g = f := by
        dsimp only [g, shift]
        rw [algHom_aeval]
        have hev : back ∘ ![X 0 + C u.1, X 1 + C u.2] = MvPolynomial.X := by
          funext i; fin_cases i <;> simp [back]
        rw [hev, aeval_X_left]; rfl
      rw [← hback]
      have hg1 : g.totalDegree ≤ 1 := by
        rw [hg_eq]
        exact (totalDegree_add _ _).trans (max_le
          ((totalDegree_mul _ _).trans (by simp))
          ((totalDegree_mul _ _).trans (by simp)))
      exact (totalDegree_aeval_le_of_deg_le_one (g := ![X 0 - C u.1, X 1 - C u.2]) (by
        intro i; fin_cases i
        · exact (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
        · exact (totalDegree_sub _ _).trans (max_le (by simp) (by simp))) g).trans hg1
    omega
  -- Use Y = t * X: g(X, t X) = X * ((c10 + c01 t) + (c20 + c11 t + c02 t^2) X).
  let L_t : RatFunc K := RatFunc.C c10 + RatFunc.C c01 * RatFunc.X
  let Q_t : RatFunc K := RatFunc.C c20 + RatFunc.C c11 * RatFunc.X + RatFunc.C c02 * RatFunc.X ^ 2
  have hL_ne : L_t ≠ 0 := by
    intro h0
    have hpoly : (Polynomial.C c10 + Polynomial.C c01 * Polynomial.X : Polynomial K) = 0 := by
      apply RatFunc.algebraMap_injective K
      simpa only [L_t, map_add, map_mul, map_zero, RatFunc.algebraMap_C, RatFunc.algebraMap_X] using h0
    rcases hlin with h10 | h01
    · have := congrArg (fun p : Polynomial K => p.coeff 0) hpoly; simp [h10] at this
    · have := congrArg (fun p : Polynomial K => p.coeff 1) hpoly; simp [h01] at this
  have hQ_ne : Q_t ≠ 0 := by
    intro h0
    have hpoly : (Polynomial.C c20 + Polynomial.C c11 * Polynomial.X +
        Polynomial.C c02 * Polynomial.X ^ 2 : Polynomial K) = 0 := by
      apply RatFunc.algebraMap_injective K
      simpa only [Q_t, map_add, map_mul, map_pow, map_zero, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X] using h0
    rcases hquad with h20 | h11 | h02
    · have := congrArg (fun p : Polynomial K => p.coeff 0) hpoly; simp [h20] at this
    · have := congrArg (fun p : Polynomial K => p.coeff 1) hpoly; simp [h11] at this
    · have := congrArg (fun p : Polynomial K => p.coeff 2) hpoly; simp [h02] at this
  let x_t : RatFunc K := -L_t / Q_t
  let y_t : RatFunc K := RatFunc.X * x_t
  have hx_ne : x_t ≠ 0 := div_ne_zero (neg_ne_zero.mpr hL_ne) hQ_ne
  refine ⟨x_t + RatFunc.C u.1, y_t + RatFunc.C u.2, ?_, ?_⟩
  · have hcomp : aeval ![x_t + RatFunc.C u.1, y_t + RatFunc.C u.2] f =
        aeval ![x_t, y_t] g := by
      dsimp only [g, shift]
      rw [algHom_aeval]
      refine congrArg (fun v => aeval v f) ?_
      funext i; fin_cases i <;> simp [RatFunc.algebraMap_eq_C]
    rw [hcomp, hg_eq]
    simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    change RatFunc.C c10 * x_t + RatFunc.C c01 * y_t +
      RatFunc.C c20 * x_t ^ 2 + RatFunc.C c11 * (x_t * y_t) + RatFunc.C c02 * y_t ^ 2 = 0
    have heq : RatFunc.C c10 * x_t + RatFunc.C c01 * y_t +
        RatFunc.C c20 * x_t ^ 2 + RatFunc.C c11 * (x_t * y_t) + RatFunc.C c02 * y_t ^ 2 =
        x_t * (L_t + Q_t * x_t) := by
      dsimp only [y_t, L_t, Q_t]; ring
    rw [heq]
    have h0 : L_t + Q_t * x_t = 0 := by dsimp only [x_t]; field_simp [hQ_ne]; ring
    rw [h0, mul_zero]
  · intro ⟨hxa, hya⟩
    have hx' : IsAlgebraic K x_t := by
      have : x_t = (x_t + RatFunc.C u.1) - algebraMap K (RatFunc K) u.1 := by
        simp [RatFunc.algebraMap_eq_C]
      rw [this]; exact hxa.sub (isAlgebraic_algebraMap u.1)
    have hy' : IsAlgebraic K y_t := by
      have : y_t = (y_t + RatFunc.C u.2) - algebraMap K (RatFunc K) u.2 := by
        simp [RatFunc.algebraMap_eq_C]
      rw [this]; exact hya.sub (isAlgebraic_algebraMap u.2)
    have hX : IsAlgebraic K (RatFunc.X : RatFunc K) := by
      have : (RatFunc.X : RatFunc K) = y_t * x_t⁻¹ := by dsimp only [y_t]; field_simp [hx_ne]
      rw [this]; exact hy'.mul hx'.inv
    exact ratFunc_X_not_isAlgebraic hX

theorem totalDegree_ge_three_of_one {l : L} (hl : one l) : 3 ≤ (poly l).totalDegree := by
  by_contra hlt
  push Not at hlt
  have hd : (extK l).totalDegree < 3 := by rwa [totalDegree_extK]
  have hcases : (extK l).totalDegree = 0 ∨ (extK l).totalDegree = 1 ∨ (extK l).totalDegree = 2 := by
    omega
  have haeval_extK : ∀ x y : RatFunc K, aeval ![x, y] (extK l) = aeval ![x, y] (poly l) := by
    intro x y
    simp only [extK, aeval_def, eval₂_map]
    congr 1
  rcases hcases with h0 | h1 | h2
  · have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    have hne : (extK l).coeff 0 ≠ 0 := by
      intro hc; rw [hc, map_zero] at hC; exact hl.1.ne_zero hC
    exact hl.1.not_isUnit (by
      change IsUnit (extK l)
      rw [hC]; exact (isUnit_iff_ne_zero.mpr hne).map C)
  · obtain ⟨x, y, hxy, htr⟩ := ratFunc_param_of_linear hl.1 h1
    apply hl.2.2
    refine ⟨x, y, ?_, htr⟩
    rwa [← haeval_extK]
  · obtain ⟨x, y, hxy, htr⟩ := ratFunc_param_of_quadratic hl.1 h2
    apply hl.2.2
    refine ⟨x, y, ?_, htr⟩
    rwa [← haeval_extK]

/-! ### Section 2: Rational places on a function field over `ℚ` -/

abbrev QPlace (F : Type) [Field F] [Algebra ℚ F] :=
  {v : Subalgebra ℚ F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}

/-- A `ℚ`-rational place: valuation subring with a `ℚ`-algebra evaluation to `ℚ`. -/
structure RatPlace (F : Type) [Field F] [Algebra ℚ F] where
  v : Subalgebra ℚ F
  proper : v ≠ ⊤
  val : ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v
  res : v →ₐ[ℚ] ℚ

namespace RatPlace

variable {F : Type} [Field F] [Algebra ℚ F]

def toValSubring (P : RatPlace F) : ValuationSubring F :=
  ⟨P.v.toSubring, P.val⟩

lemma mem_iff_toVal (P : RatPlace F) (x : F) : x ∈ P.v ↔ x ∈ P.toValSubring := Iff.rfl

lemma inv_mem_of_res_ne_zero (P : RatPlace F) {x : F} (hx : x ∈ P.v)
    (hres : P.res ⟨x, hx⟩ ≠ 0) : x⁻¹ ∈ P.v := by
  by_contra hinv
  have hxne : x ≠ 0 := by
    intro h0; subst h0; exact hres (map_zero P.res)
  -- In the local ring P.toValSubring, x is a non-unit, so x ∈ maximalIdeal.
  let R := P.toValSubring
  let r : R := ⟨x, hx⟩
  have hnu : ¬ IsUnit r := by
    intro hu
    obtain ⟨u, hu'⟩ := hu
    have h1 : (((u⁻¹ : Rˣ) : R)).val = x⁻¹ := by
      have hmul : (u : R).val * (((u⁻¹ : Rˣ) : R)).val = 1 :=
        congrArg Subtype.val (Units.mul_inv u)
      have hu_val : (u : R).val = x := congrArg Subtype.val hu'
      rw [hu_val] at hmul
      exact (inv_eq_of_mul_eq_one_right hmul).symm
    exact hinv (h1 ▸ (((u⁻¹ : Rˣ) : R)).property)
  -- The kernel of P.res is a maximal ideal of P.v, hence equals nonunits P.v.
  let eR : R ≃+* P.v := RingEquiv.refl _
  let φ : R →+* ℚ := P.res.toRingHom.comp eR.toRingHom
  have hsurj : Function.Surjective φ := fun q =>
    ⟨⟨algebraMap ℚ F q, P.v.algebraMap_mem q⟩, P.res.commutes q⟩
  have hmax : (RingHom.ker φ).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective φ hsurj
  have hle : RingHom.ker φ ≤ IsLocalRing.maximalIdeal R :=
    IsLocalRing.le_maximalIdeal hmax.ne_top
  have heq : RingHom.ker φ = IsLocalRing.maximalIdeal R :=
    hmax.eq_of_le (IsLocalRing.maximalIdeal.isMaximal R).ne_top hle
  have hmem : r ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal r).mpr hnu
  rw [← heq] at hmem
  exact hres hmem

lemma res_zero_of_inv_not_mem (P : RatPlace F) {x : F} (hx : x ∈ P.v)
    (hinv : x⁻¹ ∉ P.v) : P.res ⟨x, hx⟩ = 0 := by
  by_contra hne
  exact hinv (P.inv_mem_of_res_ne_zero hx hne)

lemma inv_mem_of_not_mem (P : RatPlace F) {x : F} (hx : x ∉ P.v) : x⁻¹ ∈ P.v :=
  (P.val x).resolve_left hx

lemma res_inv_zero_of_not_mem (P : RatPlace F) {x : F} (hx : x ∉ P.v) :
    P.res ⟨x⁻¹, P.inv_mem_of_not_mem hx⟩ = 0 :=
  P.res_zero_of_inv_not_mem (P.inv_mem_of_not_mem hx) (by rwa [inv_inv])

lemma div_mem (P : RatPlace F) {a b : F} (ha : a ∈ P.v) (hb : b ∈ P.v)
    (hbne : P.res ⟨b, hb⟩ ≠ 0) : a / b ∈ P.v := by
  rw [div_eq_mul_inv]
  exact P.v.mul_mem ha (P.inv_mem_of_res_ne_zero hb hbne)

lemma res_div (P : RatPlace F) {a b : F} (ha : a ∈ P.v) (hb : b ∈ P.v)
    (hbne : P.res ⟨b, hb⟩ ≠ 0) :
    P.res ⟨a / b, P.div_mem ha hb hbne⟩ = P.res ⟨a, ha⟩ / P.res ⟨b, hb⟩ := by
  have hb0 : b ≠ 0 := by intro h; subst h; exact hbne (map_zero P.res)
  have hmul : (⟨a / b, P.div_mem ha hb hbne⟩ : P.v) * ⟨b, hb⟩ = ⟨a, ha⟩ := by
    apply Subtype.ext; exact div_mul_cancel₀ a hb0
  have hres := congrArg P.res hmul
  rw [map_mul] at hres
  exact (eq_div_iff hbne).mpr hres

lemma res_unique (P Q : RatPlace F) (hv : P.v = Q.v) (x : F) (hx : x ∈ P.v) :
    P.res ⟨x, hx⟩ = Q.res ⟨x, hv ▸ hx⟩ := by
  have hsub : x - algebraMap ℚ F (P.res ⟨x, hx⟩) ∈ P.v :=
    P.v.sub_mem hx (P.v.algebraMap_mem _)
  have h0 : P.res ⟨x - algebraMap ℚ F (P.res ⟨x, hx⟩), hsub⟩ = 0 := by
    change P.res (⟨x, hx⟩ - algebraMap ℚ P.v (P.res ⟨x, hx⟩)) = 0
    simp
  by_cases heq : x = algebraMap ℚ F (P.res ⟨x, hx⟩)
  · have hQ : Q.res ⟨x, hv ▸ hx⟩ = P.res ⟨x, hx⟩ := by
      have : (⟨x, hv ▸ hx⟩ : Q.v) = algebraMap ℚ Q.v (P.res ⟨x, hx⟩) := Subtype.ext heq
      simp [this]
    exact hQ.symm
  · have hne : x - algebraMap ℚ F (P.res ⟨x, hx⟩) ≠ 0 := sub_ne_zero.mpr heq
    have hinv_not' : (x - algebraMap ℚ F (P.res ⟨x, hx⟩))⁻¹ ∉ P.v := by
      intro hinv
      have hmul : (⟨x - algebraMap ℚ F (P.res ⟨x, hx⟩), hsub⟩ : P.v) * ⟨_, hinv⟩ = 1 :=
        Subtype.ext (mul_inv_cancel₀ hne)
      have := congrArg P.res hmul
      rw [map_mul, h0, zero_mul, map_one] at this
      exact zero_ne_one this
    have hQ0 : Q.res ⟨x - algebraMap ℚ F (P.res ⟨x, hx⟩), hv ▸ hsub⟩ = 0 :=
      Q.res_zero_of_inv_not_mem (hv ▸ hsub) (hv ▸ hinv_not')
    have : (⟨x - algebraMap ℚ F (P.res ⟨x, hx⟩), hv ▸ hsub⟩ : Q.v) =
        ⟨x, hv ▸ hx⟩ - algebraMap ℚ Q.v (P.res ⟨x, hx⟩) := rfl
    rw [this, map_sub, AlgHom.commutes, sub_eq_zero] at hQ0
    exact hQ0.symm

end RatPlace

/-- Clean replacement without the dead `hinv_not` block: smooth-point place construction & uniqueness. -/
lemma smooth_place_exists_unique {F : Type} [Field F] [Algebra ℚ F]
    {x y : F} {f : QP} (hf_irred : Irreducible f) (hf_xy : MvPolynomial.aeval ![x, y] f = 0)
    (htr : ¬ (IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y))
    (hgen : IntermediateField.adjoin ℚ ({x, y} : Set F) = ⊤)
    (u : ℚ × ℚ) (hu : MvPolynomial.aeval ![u.1, u.2] f = 0)
    (hsm : ∃ i : Fin 2, MvPolynomial.aeval ![u.1, u.2] (MvPolynomial.pderiv i f) ≠ 0) :
    ∃ P : RatPlace F,
      ∃ (hx : x ∈ P.v) (hy : y ∈ P.v),
        P.res ⟨x, hx⟩ = u.1 ∧ P.res ⟨y, hy⟩ = u.2 ∧
        ∀ Q : RatPlace F, ∀ (hxQ : x ∈ Q.v) (hyQ : y ∈ Q.v),
          Q.res ⟨x, hxQ⟩ = u.1 → Q.res ⟨y, hyQ⟩ = u.2 → Q.v = P.v := by
  classical
  -- Build the coordinate ring A = ℚ[x, y] inside F.
  let A : Subalgebra ℚ F := Algebra.adjoin ℚ ({x, y} : Set F)
  have hFrac : IsFractionRing A F := by
    refine ⟨?_, ?_, ?_⟩
    · intro y
      exact isUnit_iff_ne_zero.mpr (fun h0 => mem_nonZeroDivisors_iff_ne_zero.mp y.2 (Subtype.ext h0))
    · intro z
      have hz : z ∈ IntermediateField.adjoin ℚ ({x, y} : Set F) := by rw [hgen]; trivial
      have hrange : Set.range ![x, y] = ({x, y} : Set F) := by
        ext w; constructor
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · rintro (rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
      rw [← hrange] at hz
      obtain ⟨p, q, hz_eq⟩ := (IntermediateField.mem_adjoin_range_iff ℚ ![x, y] z).mp hz
      by_cases hq : aeval ![x, y] q = 0
      · refine ⟨⟨0, ⟨1, one_mem _⟩⟩, ?_⟩
        change z * 1 = 0
        rw [mul_one, hz_eq, hq, div_zero]
      · have hmemA : ∀ r : QP, aeval ![x, y] r ∈ A := by
          intro r
          induction r using MvPolynomial.induction_on with
          | C c => simpa using A.algebraMap_mem c
          | add p1 p2 h1 h2 => rw [map_add]; exact A.add_mem h1 h2
          | mul_X p1 i h1 =>
            rw [map_mul, aeval_X]
            refine A.mul_mem h1 ?_
            fin_cases i
            · exact Algebra.subset_adjoin (by simp)
            · exact Algebra.subset_adjoin (by simp)
        have hpA : aeval ![x, y] p ∈ A := hmemA p
        have hqA : aeval ![x, y] q ∈ A := hmemA q
        have hq_nzd : (⟨aeval ![x, y] q, hqA⟩ : A) ∈ nonZeroDivisors A :=
          mem_nonZeroDivisors_of_ne_zero (fun h0 => hq (congrArg Subtype.val h0))
        refine ⟨⟨⟨aeval ![x, y] p, hpA⟩, ⟨⟨aeval ![x, y] q, hqA⟩, hq_nzd⟩⟩, ?_⟩
        change z * aeval ![x, y] q = aeval ![x, y] p
        rw [hz_eq, div_mul_cancel₀ _ hq]
    · intro a b h
      exact ⟨1, by simp [Subtype.ext h]⟩
  have hNoeth : IsNoetherianRing A := by
    let φ : QP →ₐ[ℚ] A := aeval (fun i : Fin 2 =>
      (⟨(![x, y] : Fin 2 → F) i, by fin_cases i <;> exact Algebra.subset_adjoin (by simp)⟩ : A))
    have hsurj : Function.Surjective φ := by
      intro ⟨z, hz⟩
      have hsub : A ≤ (A.val.comp φ).range := by
        rw [Algebra.adjoin_le_iff]
        rintro w (rfl | rfl)
        · exact ⟨X 0, by simp [φ]⟩
        · exact ⟨X 1, by simp [φ]⟩
      obtain ⟨p, hp⟩ := hsub hz
      exact ⟨p, Subtype.ext hp⟩
    exact isNoetherianRing_of_surjective QP A φ.toRingHom hsurj
  -- Define evaluation e : A →ₐ[ℚ] ℚ sending x ↦ u.1, y ↦ u.2.
  have hker : ∀ r : QP, aeval ![x, y] r = 0 → f ∣ r := by
    intro r hr
    apply PlaneG0.plane_kernel f ![x, y] hf_irred hf_xy ?_ r hr
    by_contra! halg
    exact htr ⟨not_not.mp (halg 0), not_not.mp (halg 1)⟩
  let xA : Fin 2 → A := fun i =>
    ⟨(![x, y] : Fin 2 → F) i, by fin_cases i <;> exact Algebra.subset_adjoin (by simp)⟩
  have hgenA : Algebra.adjoin ℚ (Set.range xA) = ⊤ := by
    apply top_unique
    intro ⟨z, hz⟩ _
    have hle : A ≤ (A.val.comp (Algebra.adjoin ℚ (Set.range xA)).val).range := by
      rw [Algebra.adjoin_le_iff]
      rintro w (rfl | rfl)
      · exact ⟨⟨xA 0, Algebra.subset_adjoin ⟨0, rfl⟩⟩, rfl⟩
      · exact ⟨⟨xA 1, Algebra.subset_adjoin ⟨1, rfl⟩⟩, rfl⟩
    obtain ⟨⟨w, hw⟩, hweq⟩ := hle hz
    have : (⟨z, hz⟩ : A) = w := Subtype.ext hweq.symm
    rwa [this]
  have htrA : ¬ (IsAlgebraic ℚ (xA 0) ∧ IsAlgebraic ℚ (xA 1)) := by
    rintro ⟨⟨p0, hp0, he0⟩, ⟨p1, hp1, he1⟩⟩
    refine htr ⟨⟨p0, hp0, ?_⟩, ⟨p1, hp1, ?_⟩⟩
    · have := congrArg A.val he0
      rwa [map_zero, ← Polynomial.aeval_algHom_apply] at this
    · have := congrArg A.val he1
      rwa [map_zero, ← Polynomial.aeval_algHom_apply] at this
  have hfA : aeval xA f = 0 := by
    apply Subtype.ext
    change A.val (aeval xA f) = 0
    rw [algHom_aeval]
    have hcomp : A.val ∘ xA = ![x, y] := by funext i; fin_cases i <;> rfl
    simpa only [hcomp] using hf_xy
  -- Build e : A →ₐ[ℚ] ℚ via quotient of QP by ker (aeval xA).
  let φA : QP →ₐ[ℚ] A := aeval xA
  have hφA_surj : Function.Surjective φA := by
    intro a
    have ha : a ∈ φA.range := by rw [aeval_range, hgenA]; trivial
    exact ha
  have hker_le : RingHom.ker φA.toRingHom ≤ RingHom.ker (aeval ![u.1, u.2] : QP →ₐ[ℚ] ℚ).toRingHom := by
    intro r hr
    have hr0 : aeval ![x, y] r = 0 := by
      have := congrArg Subtype.val hr
      change A.val (aeval xA r) = 0 at this
      rw [algHom_aeval] at this
      have hcomp : A.val ∘ xA = ![x, y] := by funext i; fin_cases i <;> rfl
      simpa only [hcomp] using this
    obtain ⟨q, rfl⟩ := hker r hr0
    change aeval ![u.1, u.2] (f * q) = 0
    rw [map_mul, hu, zero_mul]
  let eRing : A →+* ℚ :=
    (Ideal.Quotient.lift (RingHom.ker φA.toRingHom) (aeval ![u.1, u.2]).toRingHom
      (fun r hr => hker_le hr)).comp
      (RingHom.quotientKerEquivOfSurjective hφA_surj).symm.toRingHom
  have heRing_apply : ∀ r : QP, eRing (φA r) = aeval ![u.1, u.2] r := by
    intro r
    dsimp only [eRing, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    have h1 : (RingHom.quotientKerEquivOfSurjective hφA_surj).symm (φA r) =
        Ideal.Quotient.mk (RingHom.ker φA.toRingHom) r := by
      apply (RingHom.quotientKerEquivOfSurjective hφA_surj).injective
      rw [RingEquiv.apply_symm_apply]
      rfl
    rw [h1]
    rfl
  let e : A →ₐ[ℚ] ℚ :=
    { toRingHom := eRing
      commutes' := fun q => by
        have hq : algebraMap ℚ A q = φA (C q) := by simp [φA]
        change eRing (algebraMap ℚ A q) = q
        rw [hq, heRing_apply, aeval_C]
        rfl }
  have he_x : e (xA 0) = u.1 := by
    have : xA 0 = φA (X 0) := by simp [φA]
    rw [this]; exact (heRing_apply (X 0)).trans (by simp)
  have he_y : e (xA 1) = u.2 := by
    have : xA 1 = φA (X 1) := by simp [φA]
    rw [this]; exact (heRing_apply (X 1)).trans (by simp)
  have he_comp : e ∘ xA = ![u.1, u.2] := by
    funext i; fin_cases i
    · exact he_x
    · exact he_y
  -- Apply FAff.localParam and FAff.liftPlace!
  obtain ⟨t, ht_ne, het, hdiv⟩ :=
    FAff.localParam xA hgenA htrA e f hfA (by rwa [he_comp])
  obtain ⟨v, hv_prop, hv_val, fv, hfv⟩ :=
    FAff.liftPlace (K := ℚ) (A := A) (F := F) e t ht_ne het hdiv
  let P : RatPlace F := ⟨v, hv_prop, hv_val, fv⟩
  obtain ⟨hxP, hres_x⟩ := hfv (xA 0)
  obtain ⟨hyP, hres_y⟩ := hfv (xA 1)
  have hxP' : x ∈ P.v := hxP
  have hyP' : y ∈ P.v := hyP
  refine ⟨P, hxP', hyP', hres_x.trans he_x, hres_y.trans he_y, ?_⟩
  -- Uniqueness: any Q with x, y ∈ Q.v and Q.res (x, y) = u must have Q.v = P.v!
  intro Q hxQ hyQ hQx hQy
  have hAQ : ∀ a : A, ∃ ha : (a : F) ∈ Q.v, Q.res ⟨a, ha⟩ = e a := by
    intro a
    obtain ⟨r, rfl⟩ := hφA_surj a
    have hmem : (φA r : F) ∈ Q.v := by
      have h1 : (φA r : F) = aeval ![x, y] r := by
        change A.val (aeval xA r) = aeval ![x, y] r
        rw [algHom_aeval]
        have hcomp : A.val ∘ xA = ![x, y] := by funext i; fin_cases i <;> rfl
        rw [hcomp]
      rw [h1]; clear h1
      induction r using MvPolynomial.induction_on with
      | C c => simpa using Q.v.algebraMap_mem c
      | add p1 p2 ih1 ih2 => rw [map_add]; exact Q.v.add_mem ih1 ih2
      | mul_X p1 i ih1 =>
        rw [map_mul, aeval_X]
        refine Q.v.mul_mem ih1 ?_
        fin_cases i
        · exact hxQ
        · exact hyQ
    refine ⟨hmem, ?_⟩
    rw [show e (φA r) = aeval ![u.1, u.2] r from heRing_apply r]
    have hsub : (⟨(φA r : F), hmem⟩ : Q.v) =
        aeval (fun i : Fin 2 => (⟨(![x, y] : Fin 2 → F) i, by fin_cases i <;> assumption⟩ : Q.v)) r := by
      apply Subtype.ext
      change A.val (aeval xA r) = Q.v.val (aeval _ r)
      rw [algHom_aeval, algHom_aeval]
      refine congrArg (fun v => aeval v r) ?_
      funext i; fin_cases i <;> rfl
    rw [hsub, algHom_aeval]
    refine congrArg (fun v => aeval v r) ?_
    funext i; fin_cases i
    · exact hQx
    · exact hQy
  -- Prove P.v ≤ Q.v: P.v is generated as Localization of A at ker e.
  -- Even simpler: show P.v ≤ Q.v by showing any z ∈ P.v has z ∈ Q.v, and Q.v ≤ P.v directly!
  -- First note: for any a ∈ A, a ∈ P.v and P.res a = e a.
  -- Check P.v ≤ Q.v: if z ∈ P.v \ Q.v, then z⁻¹ ∈ Q.v with Q.res z⁻¹ = 0; write z = a / b in Frac(A).
  -- Actually, use the explicit characterization: every z ∈ P.v has z = a / b with a, b ∈ A, e b ≠ 0?
  -- Even simpler without peeking inside liftPlace: t ∈ A has P.res t = 0 and Q.res t = 0, AND
  -- every element of P.v with P.res = 0 is divisible by t? Let's prove P.v = Q.v via t directly!
  have ht_memP : (t : F) ∈ P.v := (hfv t).1
  have ht_resP : P.res ⟨(t : F), ht_memP⟩ = 0 := (hfv t).2.trans het
  have ht_memQ : (t : F) ∈ Q.v := (hAQ t).1
  have ht_resQ : Q.res ⟨(t : F), ht_memQ⟩ = 0 := (hAQ t).2.trans het
  have ht_F_ne : (t : F) ≠ 0 := Subtype.coe_ne_coe.mpr ht_ne
  -- Key claim: for any nonzero a ∈ A, ∃ k : ℕ, ∃ b c : A, e b ≠ 0 ∧ e c ≠ 0 ∧ b * a = c * t ^ k!
  -- Wait: even simpler! In A, for any z ∈ F, write z = a / b with a, b ∈ A, b ≠ 0.
  -- Since (t : F) ∈ P.v ∩ Q.v and both have res t = 0, we check:
  -- For any a ∈ A, by Noetherianity of A_p (or directly): let I_n = {a ∈ A | ∃ b, e b ≠ 0 ∧ t^n ∣ b * a}.
  -- Actually, we can build the exact DVR R = Localization.subalgebra F (ker e).primeCompl directly
  -- and show BOTH P.v = R and Q.v = R!
  -- Wait: if R ⊆ P.v and R ⊆ Q.v and R is a valuation subring with maximal ideal generated by t,
  -- then ANY RatPlace W with R ⊆ W.v and W.res t = 0 MUST have W.v = R!
  -- Because if w ∈ W.v \ R, then w⁻¹ ∈ m_R = t * R, so w⁻¹ = t * r (r ∈ R ⊆ W.v),
  -- hence 1 = t * (r * w) in W.v, giving 1 = W.res t * W.res (r * w) = 0, contradiction!
  -- LET'S USE THAT EXACT 10-LINE ARGUMENT!
  let pI := RingHom.ker e.toRingHom
  have hpI : pI.IsPrime := RingHom.ker_isPrime e.toRingHom
  let R := Localization.subalgebra F pI.primeCompl pI.primeCompl_le_nonZeroDivisors
  haveI : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R pI
  haveI : IsNoetherianRing R := IsLocalization.isNoetherianRing pI.primeCompl R inferInstance
  have hprinc : (IsLocalRing.maximalIdeal R).IsPrincipal := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal pI R]
    refine ⟨⟨algebraMap A R t, le_antisymm ?_ ?_⟩⟩
    · apply Ideal.map_le_iff_le_comap.mpr
      intro a ha
      obtain ⟨b, hb, hba⟩ := hdiv a ha
      have hu : IsUnit (algebraMap A R b) := IsLocalization.map_units R (⟨b, hb⟩ : pI.primeCompl)
      change algebraMap A R a ∈ Ideal.span {algebraMap A R t}
      apply Ideal.mem_span_singleton.mpr
      apply hu.dvd_mul_left.mp
      rw [← map_mul]
      exact map_dvd (algebraMap A R) hba
    · apply Submodule.span_le.mpr
      exact Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ (show t ∈ pI from het))
  have hvr : ValuationRing R :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R).out 5 2).mp hprinc
  have hR_val : ∀ z : F, z ∈ R ∨ z⁻¹ ∈ R := by
    intro z
    rcases ValuationRing.isInteger_or_isInteger R z with ⟨r, hr⟩ | ⟨r, hr⟩
    · left; simpa [← hr] using r.property
    · right; simpa [← hr] using r.property
  have hR_eq : ∀ W : RatPlace F, (∀ a : A, ∃ ha : (a : F) ∈ W.v, W.res ⟨a, ha⟩ = e a) →
      W.v = R.restrictScalars ℚ := by
    intro W hW
    have hle : R.restrictScalars ℚ ≤ W.v := by
      intro z hz
      obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj pI.primeCompl (⟨z, hz⟩ : R)
      have habF : z * (b : F) = (a : F) := congrArg Subtype.val hab
      have hb0 : (b : F) ≠ 0 := Subtype.coe_ne_coe.mpr (fun h0 : b = 0 => hb (show e b = 0 by rw [h0, map_zero]))
      have hz_eq : z = (a : F) / (b : F) := eq_div_of_mul_eq hb0 habF
      rw [hz_eq]
      obtain ⟨haW, _⟩ := hW a
      obtain ⟨hbW, hbres⟩ := hW b
      exact W.div_mem haW hbW (hbres.trans_ne hb)
    apply le_antisymm _ hle
    intro z hzW
    by_contra hzR
    have hz_ne : z ≠ 0 := fun h0 => hzR (h0 ▸ R.zero_mem)
    have hinvR : z⁻¹ ∈ R := (hR_val z).resolve_left hzR
    have hinv_nu : ¬ IsUnit (⟨z⁻¹, hinvR⟩ : R) := by
      intro hu
      obtain ⟨u, hu'⟩ := hu
      have h1 : (((u⁻¹ : Rˣ) : R)).val = z := by
        have hmul : (u : R).val * (((u⁻¹ : Rˣ) : R)).val = 1 := congrArg Subtype.val (Units.mul_inv u)
        have hu_val : (u : R).val = z⁻¹ := congrArg Subtype.val hu'
        rw [hu_val] at hmul
        exact (inv_eq_of_mul_eq_one_right hmul).symm.trans (inv_inv z)
      exact hzR (h1 ▸ (((u⁻¹ : Rˣ) : R)).property)
    have hinv_max : (⟨z⁻¹, hinvR⟩ : R) ∈ IsLocalRing.maximalIdeal R :=
      (IsLocalRing.mem_maximalIdeal (⟨z⁻¹, hinvR⟩ : R)).mpr hinv_nu
    have hmax_span : IsLocalRing.maximalIdeal R = Ideal.span {algebraMap A R t} := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal pI R]
      apply le_antisymm
      · apply Ideal.map_le_iff_le_comap.mpr
        intro a ha
        obtain ⟨b, hb, hba⟩ := hdiv a ha
        have hu : IsUnit (algebraMap A R b) := IsLocalization.map_units R (⟨b, hb⟩ : pI.primeCompl)
        change algebraMap A R a ∈ Ideal.span {algebraMap A R t}
        apply Ideal.mem_span_singleton.mpr
        apply hu.dvd_mul_left.mp
        rw [← map_mul]
        exact map_dvd (algebraMap A R) hba
      · apply Submodule.span_le.mpr
        exact Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ (show t ∈ pI from het))
    rw [hmax_span, Ideal.mem_span_singleton] at hinv_max
    obtain ⟨r, hr⟩ := hinv_max
    have hmulF : (t : F) * ((r : F) * z) = 1 := by
      have hrF : z⁻¹ = (t : F) * (r : F) := congrArg Subtype.val hr
      calc
        (t : F) * ((r : F) * z) = ((t : F) * (r : F)) * z := by ring
        _ = z⁻¹ * z := by rw [← hrF]
        _ = 1 := inv_mul_cancel₀ hz_ne
    obtain ⟨htW, htres⟩ := hW t
    have hrzW : (r : F) * z ∈ W.v := W.v.mul_mem (hle r.property) hzW
    have h1W : (⟨(t : F), htW⟩ : W.v) * ⟨(r : F) * z, hrzW⟩ = 1 := Subtype.ext hmulF
    have h1 := congrArg W.res h1W
    rw [map_mul, htres, het, zero_mul, map_one] at h1
    exact zero_ne_one h1
  exact (hR_eq Q hAQ).trans (hR_eq P hfv).symm

/-! ### Section 3: Unique place at infinity on a short Weierstrass curve `y² = x³ + a x + b` -/

lemma weierstrass_inf_place_exists_unique {F : Type} [Field F] [Algebra ℚ F]
    {x y : F} {a b : ℚ} (hdisc : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (heq : y ^ 2 = x ^ 3 + algebraMap ℚ F a * x + algebraMap ℚ F b)
    (htr : ¬ (IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y))
    (hgen : IntermediateField.adjoin ℚ ({x, y} : Set F) = ⊤) :
    ∃ Pinf : RatPlace F,
      x ∉ Pinf.v ∧ y ∉ Pinf.v ∧
      ∀ Q : RatPlace F, (x ∉ Q.v ∨ y ∉ Q.v) → Q.v = Pinf.v := by
  classical
  have hy_ne : y ≠ 0 := by
    intro h0
    apply htr
    refine ⟨?_, h0 ▸ isAlgebraic_zero⟩
    refine ⟨Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b, ?_, ?_⟩
    · intro hp
      have := congrArg (fun p : Polynomial ℚ => p.coeff 3) hp
      simp at this
    · simpa [h0, eq_comm] using heq
  let z : F := -x / y
  let w : F := -1 / y
  have hw_ne : w ≠ 0 := div_ne_zero (by norm_num) hy_ne
  have hx_zw : x = z / w := by dsimp only [z, w]; field_simp [hy_ne]
  have hy_zw : y = -1 / w := by dsimp only [w]; field_simp [hy_ne]
  have hgen_zw : IntermediateField.adjoin ℚ ({z, w} : Set F) = ⊤ := by
    apply top_unique
    rw [← hgen, IntermediateField.adjoin_le_iff]
    rintro u (rfl | rfl)
    · rw [hx_zw]
      exact IntermediateField.div_mem _ (IntermediateField.subset_adjoin _ _ (by simp))
        (IntermediateField.subset_adjoin _ _ (by simp))
    · rw [hy_zw]
      exact IntermediateField.div_mem _ (IntermediateField.neg_mem _ (IntermediateField.one_mem _))
        (IntermediateField.subset_adjoin _ _ (by simp))
  have htr_zw : ¬ (IsAlgebraic ℚ z ∧ IsAlgebraic ℚ w) := by
    rintro ⟨hz, hw⟩
    apply htr
    refine ⟨?_, ?_⟩
    · rw [hx_zw, div_eq_mul_inv]; exact hz.mul hw.inv
    · rw [hy_zw, div_eq_mul_inv]; exact (isAlgebraic_one.neg).mul hw.inv
  let f_inf : QP := X 1 - X 0 ^ 3 - C a * X 0 * X 1 ^ 2 - C b * X 1 ^ 3
  have hf_zw : aeval ![z, w] f_inf = 0 := by
    simp only [f_inf, map_sub, map_mul, map_pow, aeval_X, aeval_C, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    dsimp only [z, w]
    field_simp [hy_ne]
    linear_combination -heq
  have hf_irred : Irreducible f_inf := by
    -- f_inf = -(X 0^3 + a X 1^2 X 0 + (b X 1^3 - X 1)) is monic cubic in X 0 over ℚ[X 1],
    -- irreducible by Eisenstein at X 1 = 0!
    let p_inf : Polynomial (Polynomial ℚ) :=
      Polynomial.X ^ 3 + Polynomial.C (Polynomial.C a * Polynomial.X ^ 2) * Polynomial.X +
        Polynomial.C (Polynomial.C b * Polynomial.X ^ 3 - Polynomial.X)
    have hp_coeff3 : p_inf.coeff 3 = 1 := by
      dsimp only [p_inf]
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      simp
    have hp_deg : p_inf.natDegree = 3 := by
      apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      · exact (Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
            ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
          ((Polynomial.natDegree_C _).le.trans (by omega)))
      · rw [hp_coeff3]; exact one_ne_zero
    have hp_mon : p_inf.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hp_deg, hp_coeff3]
    have hp_irred : Irreducible p_inf := by
      rw [hp_mon.irreducible_iff_irreducible_map_fraction_map (K := FractionRing (Polynomial ℚ))]
      apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      · have hmd : (p_inf.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))).natDegree = 3 := by
          rw [hp_mon.natDegree_map]; exact hp_deg
        rw [hmd]; decide
      · intro r hr
        have hint : IsIntegral (Polynomial ℚ) r := ⟨p_inf, hp_mon, by
          simpa [Polynomial.IsRoot, Polynomial.eval_map] using hr⟩
        obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
        have hq_eq : q ^ 3 + Polynomial.C a * Polynomial.X ^ 2 * q +
            Polynomial.C b * Polynomial.X ^ 3 - Polynomial.X = 0 := by
          apply IsFractionRing.injective (Polynomial ℚ) (FractionRing (Polynomial ℚ))
          have h0 : r ^ 3 + algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
              (Polynomial.C a * Polynomial.X ^ 2) * r +
              algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
              (Polynomial.C b * Polynomial.X ^ 3 - Polynomial.X) = 0 := by
            simpa [p_inf, Polynomial.IsRoot, Polynomial.eval_map] using hr
          rw [← hq] at h0
          simpa [map_add, map_sub, map_mul, map_pow, add_sub_assoc] using h0
        have hq0 : q.eval 0 = 0 := by
          have hev := congrArg (Polynomial.eval 0) hq_eq
          simp at hev
          exact hev
        obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
        rw [Polynomial.C_0, sub_zero] at hs
        have hX_eq : Polynomial.X * (Polynomial.X ^ 2 * (s ^ 3 + Polynomial.C a * s + Polynomial.C b) - 1) = 0 := by
          linear_combination hq_eq - (q ^ 2 + q * (Polynomial.X * s) + (Polynomial.X * s) ^ 2 +
            Polynomial.C a * Polynomial.X ^ 2) * (by rw [hs]; ring : q - Polynomial.X * s = 0)
        have hfac0 : Polynomial.X ^ 2 * (s ^ 3 + Polynomial.C a * s + Polynomial.C b) - 1 = 0 :=
          (mul_eq_zero.mp hX_eq).resolve_left Polynomial.X_ne_zero
        have hev0 := congrArg (Polynomial.eval 0) hfac0
        simp at hev0
    let e1 : MvPolynomial (Fin 1) ℚ ≃+* Polynomial ℚ :=
      (MvPolynomial.finSuccEquiv ℚ 0).toRingEquiv.trans
        (Polynomial.mapEquiv (MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0)).toRingEquiv)
    let toPoly : QP ≃+* Polynomial (Polynomial ℚ) :=
      (MvPolynomial.finSuccEquiv ℚ 1).toRingEquiv.trans (Polynomial.mapEquiv e1)
    have hmap : toPoly (-f_inf) = p_inf := by
      have hneg : -f_inf = X 0 ^ 3 + C a * X 1 ^ 2 * X 0 + (C b * X 1 ^ 3 - X 1) := by
        dsimp only [f_inf]; ring
      rw [hneg]
      have hX1 : toPoly (X 1) = Polynomial.C Polynomial.X := by
        have h1 : (MvPolynomial.finSuccEquiv ℚ 1) (X (1 : Fin 2)) = Polynomial.C (X (0 : Fin 1)) :=
          MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
        have h2 : e1 (X (0 : Fin 1)) = Polynomial.X := by
          dsimp only [e1]
          rw [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, MvPolynomial.finSuccEquiv_X_zero,
            Polynomial.mapEquiv_apply, Polynomial.map_X]
        dsimp only [toPoly]
        rw [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, h1,
          Polynomial.mapEquiv_apply, Polynomial.map_C, RingEquiv.coe_toRingHom, h2]
      have hX0 : toPoly (X 0) = Polynomial.X := by
        dsimp only [toPoly]
        rw [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, MvPolynomial.finSuccEquiv_X_zero,
          Polynomial.mapEquiv_apply, Polynomial.map_X]
      have hC : ∀ c : ℚ, toPoly (C c) = Polynomial.C (Polynomial.C c) := fun c => by
        have h1 : (MvPolynomial.finSuccEquiv ℚ 1) (C c) = Polynomial.C (C c) :=
          (MvPolynomial.finSuccEquiv ℚ 1).commutes c
        have h2a : (MvPolynomial.finSuccEquiv ℚ 0) (C c) = Polynomial.C (C c) :=
          (MvPolynomial.finSuccEquiv ℚ 0).commutes c
        have h2 : e1 (C c) = Polynomial.C c := by
          dsimp only [e1]
          rw [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, h2a,
            Polynomial.mapEquiv_apply, Polynomial.map_C]
          congr 1
          exact (MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0)).commutes c
        dsimp only [toPoly]
        rw [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, h1,
          Polynomial.mapEquiv_apply, Polynomial.map_C, RingEquiv.coe_toRingHom, h2]
      simp only [map_add, map_sub, map_mul, map_pow, hX0, hX1, hC, p_inf]
    have hneg_irred : Irreducible (-f_inf) :=
      (MulEquiv.irreducible_iff toPoly.toMulEquiv).mp (hmap ▸ hp_irred)
    exact Associated.irreducible ⟨-1, by simp⟩ hneg_irred
  have hsm_inf : ∃ i : Fin 2, aeval ![(0 : ℚ), (0 : ℚ)] (pderiv i f_inf) ≠ 0 := by
    refine ⟨1, ?_⟩
    simp [f_inf]
  have hf_00 : aeval ![(0 : ℚ), (0 : ℚ)] f_inf = 0 := by simp [f_inf]
  obtain ⟨Pinf, hzP, hwP, hres_z, hres_w, huniq⟩ :=
    smooth_place_exists_unique hf_irred hf_zw htr_zw hgen_zw (0, 0) hf_00 hsm_inf
  have hx_not : x ∉ Pinf.v := by
    intro hxP
    have hy_not : y ∉ Pinf.v := by
      intro hyP
      have h1 : (⟨w, hwP⟩ : Pinf.v) * ⟨y, hyP⟩ = -1 := by
        apply Subtype.ext; change w * y = -1; dsimp only [w]; field_simp [hy_ne]
      have hres := congrArg Pinf.res h1
      rw [map_mul, hres_w, zero_mul, map_neg, map_one] at hres
      exact zero_ne_one (neg_eq_zero.mp hres.symm).symm
    -- If x ∈ Pinf.v, then y² = x³ + a x + b ∈ Pinf.v, so y ∈ Pinf.v (by valuation property!).
    have hy2 : y ^ 2 ∈ Pinf.v := by
      rw [heq]
      exact Pinf.v.add_mem (Pinf.v.add_mem (Pinf.v.pow_mem hxP 3)
        (Pinf.v.mul_mem (Pinf.v.algebraMap_mem a) hxP)) (Pinf.v.algebraMap_mem b)
    have hinv_y : y⁻¹ ∈ Pinf.v := Pinf.inv_mem_of_not_mem hy_not
    have hy_mem : y ∈ Pinf.v := by
      have : y = y ^ 2 * y⁻¹ := by field_simp [hy_ne]
      rw [this]; exact Pinf.v.mul_mem hy2 hinv_y
    exact hy_not hy_mem
  have hy_not : y ∉ Pinf.v := by
    intro hyP
    have h1 : (⟨w, hwP⟩ : Pinf.v) * ⟨y, hyP⟩ = -1 := by
      apply Subtype.ext; change w * y = -1; dsimp only [w]; field_simp [hy_ne]
    have hres := congrArg Pinf.res h1
    rw [map_mul, hres_w, zero_mul, map_neg, map_one] at hres
    exact zero_ne_one (neg_eq_zero.mp hres.symm).symm
  refine ⟨Pinf, hx_not, hy_not, ?_⟩
  intro Q hQ
  have hyQ_not : y ∉ Q.v := by
    rcases hQ with hxQ_not | hyQ_not
    · intro hyQ
      -- If y ∈ Q.v and x ∉ Q.v, then x⁻¹ ∈ Q.v with Q.res x⁻¹ = 0,
      -- divide y² = x³ + a x + b by x³: y² x⁻³ = 1 + a x⁻² + b x⁻³, take Q.res => 0 = 1!
      have hx_ne : x ≠ 0 := fun h0 => hxQ_not (h0 ▸ Q.v.zero_mem)
      have hxi : x⁻¹ ∈ Q.v := Q.inv_mem_of_not_mem hxQ_not
      have hxi0 : Q.res ⟨x⁻¹, hxi⟩ = 0 := Q.res_inv_zero_of_not_mem hxQ_not
      have hrel : (⟨y, hyQ⟩ : Q.v) ^ 2 * ⟨x⁻¹, hxi⟩ ^ 3 =
          1 + algebraMap ℚ Q.v a * ⟨x⁻¹, hxi⟩ ^ 2 + algebraMap ℚ Q.v b * ⟨x⁻¹, hxi⟩ ^ 3 := by
        apply Subtype.ext
        change y ^ 2 * x⁻¹ ^ 3 = 1 + algebraMap ℚ F a * x⁻¹ ^ 2 + algebraMap ℚ F b * x⁻¹ ^ 3
        field_simp [hx_ne]
        linear_combination heq
      have hres := congrArg Q.res hrel
      simp only [map_add, map_mul, map_pow, map_one, AlgHom.commutes, hxi0,
        zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hres
      exact zero_ne_one hres
    · exact hyQ_not
  have hwQ : w ∈ Q.v := by
    have : w = -(y⁻¹) := by dsimp only [w]; ring
    rw [this]; exact Q.v.neg_mem (Q.inv_mem_of_not_mem hyQ_not)
  have hwQ0 : Q.res ⟨w, hwQ⟩ = 0 := by
    have : (⟨w, hwQ⟩ : Q.v) = -⟨y⁻¹, Q.inv_mem_of_not_mem hyQ_not⟩ := by
      apply Subtype.ext; change w = -y⁻¹; dsimp only [w]; ring
    rw [this, map_neg, Q.res_inv_zero_of_not_mem hyQ_not, neg_zero]
  have hzQ : z ∈ Q.v := by
    by_contra hz_not
    have hz_ne : z ≠ 0 := fun h0 => hz_not (h0 ▸ Q.v.zero_mem)
    have hzi : z⁻¹ ∈ Q.v := Q.inv_mem_of_not_mem hz_not
    have hzi0 : Q.res ⟨z⁻¹, hzi⟩ = 0 := Q.res_inv_zero_of_not_mem hz_not
    -- From w - z³ - a z w² - b w³ = 0, divide by z³: w z⁻³ - 1 - a w² z⁻² - b w³ z⁻³ = 0!
    have hrel : (⟨w, hwQ⟩ : Q.v) * ⟨z⁻¹, hzi⟩ ^ 3 - 1 -
        algebraMap ℚ Q.v a * ⟨w, hwQ⟩ ^ 2 * ⟨z⁻¹, hzi⟩ ^ 2 -
        algebraMap ℚ Q.v b * ⟨w, hwQ⟩ ^ 3 * ⟨z⁻¹, hzi⟩ ^ 3 = 0 := by
      apply Subtype.ext
      change w * z⁻¹ ^ 3 - 1 - algebraMap ℚ F a * w ^ 2 * z⁻¹ ^ 2 -
        algebraMap ℚ F b * w ^ 3 * z⁻¹ ^ 3 = 0
      have hf0 : w - z ^ 3 - algebraMap ℚ F a * z * w ^ 2 - algebraMap ℚ F b * w ^ 3 = 0 := by
        simpa only [f_inf, map_sub, map_mul, map_pow, aeval_X, aeval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one] using hf_zw
      field_simp [hz_ne]
      linear_combination hf0
    have hres := congrArg Q.res hrel
    simp only [map_sub, map_mul, map_pow, map_one, map_zero, AlgHom.commutes, hzi0, hwQ0,
      zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, zero_sub] at hres
    exact zero_ne_one (neg_eq_zero.mp hres).symm
  have hzQ0 : Q.res ⟨z, hzQ⟩ = 0 := by
    have hrel : (⟨z, hzQ⟩ : Q.v) ^ 3 = ⟨w, hwQ⟩ - algebraMap ℚ Q.v a * ⟨z, hzQ⟩ * ⟨w, hwQ⟩ ^ 2 -
        algebraMap ℚ Q.v b * ⟨w, hwQ⟩ ^ 3 := by
      apply Subtype.ext
      change z ^ 3 = w - algebraMap ℚ F a * z * w ^ 2 - algebraMap ℚ F b * w ^ 3
      have hf0 : w - z ^ 3 - algebraMap ℚ F a * z * w ^ 2 - algebraMap ℚ F b * w ^ 3 = 0 := by
        simpa only [f_inf, map_sub, map_mul, map_pow, aeval_X, aeval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one] using hf_zw
      linear_combination -hf0
    have hres := congrArg Q.res hrel
    simp only [map_sub, map_mul, map_pow, AlgHom.commutes, hwQ0,
      zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hres
    exact eq_zero_of_pow_eq_zero hres
  exact huniq Q hzQ hwQ hzQ0 hwQ0

/-! ### Section 4: Pole count bound and `pointed_to_short_weierstrass` -/


end Conjectures.CenterManuscripts.ModelOpenExistencePointed
