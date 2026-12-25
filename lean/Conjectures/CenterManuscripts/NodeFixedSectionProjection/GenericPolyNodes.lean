import Mathlib
import Conjectures.CenterManuscripts.NodeFixedSectionProjection.GenericPolyLaurent

noncomputable section

namespace Conjectures.CenterManuscripts.NodeAlg

open MvPolynomial IntermediateField Module Curve WithZero LaurentSeries

/-- Convert `g ∈ MvPolynomial (Fin 2) L'` into a univariate polynomial in `X₁` with coefficients
in `Polynomial L'` (representing `X₀`). -/
def mvToPolyX1 {L' : Type} [CommRing L'] (g : MvPolynomial (Fin 2) L') : Polynomial (Polynomial L') :=
  ∑ m ∈ g.support, Polynomial.C (Polynomial.C (g.coeff m) * Polynomial.X ^ m 0) * Polynomial.X ^ m 1

lemma eval_mvToPolyX1 {L' E : Type} [CommRing L'] [CommRing E] [Algebra L' E]
    (g : MvPolynomial (Fin 2) L') (x y : E) :
    (mvToPolyX1 g).eval₂ (Polynomial.aeval x).toRingHom y = aeval ![x, y] g := by
  conv_rhs => rw [MvPolynomial.as_sum g, map_sum]
  dsimp only [mvToPolyX1]
  rw [← Polynomial.coe_eval₂RingHom, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_assoc]

lemma mvToPolyX1_add {L' : Type} [CommRing L'] (f g : MvPolynomial (Fin 2) L') :
    mvToPolyX1 (f + g) = mvToPolyX1 f + mvToPolyX1 g := by
  classical
  have hsub (p : MvPolynomial (Fin 2) L') (s : Finset (Fin 2 →₀ ℕ)) (hs : p.support ⊆ s) :
      mvToPolyX1 p = ∑ m ∈ s, Polynomial.C (Polynomial.C (p.coeff m) * Polynomial.X ^ m 0) * Polynomial.X ^ m 1 := by
    dsimp only [mvToPolyX1]
    exact Finset.sum_subset hs fun m _ hm => by simp [notMem_support_iff.mp hm]
  rw [hsub (f + g) (f.support ∪ g.support) support_add,
    hsub f (f.support ∪ g.support) Finset.subset_union_left,
    hsub g (f.support ∪ g.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => by
    simp [MvPolynomial.coeff_add, map_add, add_mul]

lemma mvToPolyX1_monomial {L' : Type} [CommRing L'] (m : Fin 2 →₀ ℕ) (c : L') :
    mvToPolyX1 (monomial m c) = Polynomial.C (Polynomial.C c * Polynomial.X ^ m 0) * Polynomial.X ^ m 1 := by
  classical
  by_cases hc : c = 0
  · simp [hc, mvToPolyX1]
  · rw [mvToPolyX1, support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]

lemma mvToPolyX1_sum {L' ι : Type} [CommRing L'] (s : Finset ι) (h : ι → MvPolynomial (Fin 2) L') :
    mvToPolyX1 (∑ a ∈ s, h a) = ∑ a ∈ s, mvToPolyX1 (h a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvToPolyX1]
  | @insert a s ha ih => rw [Finset.sum_insert ha, mvToPolyX1_add, ih, Finset.sum_insert ha]

lemma mvToPolyX1_mul_X {L' : Type} [CommRing L'] (g : MvPolynomial (Fin 2) L') (i : Fin 2) :
    mvToPolyX1 (g * X i) = mvToPolyX1 g * (if i = 0 then Polynomial.C Polynomial.X else Polynomial.X) := by
  conv_lhs => rw [MvPolynomial.as_sum g, Finset.sum_mul, mvToPolyX1_sum]
  conv_rhs => rw [MvPolynomial.as_sum g, mvToPolyX1_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show monomial m (g.coeff m) * X i = monomial (m + Finsupp.single i 1) (g.coeff m) by
    rw [X, monomial_mul_monomial, mul_one], mvToPolyX1_monomial, mvToPolyX1_monomial]
  fin_cases i
  · let m' : Fin 2 →₀ ℕ := m + Finsupp.single (0 : Fin 2) 1
    change Polynomial.C (Polynomial.C (g.coeff m) * Polynomial.X ^ (m' 0)) * Polynomial.X ^ (m' 1) =
      Polynomial.C (Polynomial.C (g.coeff m) * Polynomial.X ^ m 0) * Polynomial.X ^ m 1 *
        if (0 : Fin 2) = 0 then Polynomial.C Polynomial.X else Polynomial.X
    simp only [m', Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, ite_true, pow_succ, map_mul]; ring
  · let m' : Fin 2 →₀ ℕ := m + Finsupp.single (1 : Fin 2) 1
    change Polynomial.C (Polynomial.C (g.coeff m) * Polynomial.X ^ (m' 0)) * Polynomial.X ^ (m' 1) =
      Polynomial.C (Polynomial.C (g.coeff m) * Polynomial.X ^ m 0) * Polynomial.X ^ m 1 *
        if (1 : Fin 2) = 0 then Polynomial.C Polynomial.X else Polynomial.X
    simp only [m', Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero,
      if_neg (by decide : (1 : Fin 2) ≠ 0), pow_succ]; ring

lemma derivative_mvToPolyX1_clean {L' : Type} [CommRing L'] (g : MvPolynomial (Fin 2) L') :
    (mvToPolyX1 g).derivative = mvToPolyX1 (pderiv 1 g) := by
  have hm0 : mvToPolyX1 (0 : MvPolynomial (Fin 2) L') = 0 := by simp [mvToPolyX1]
  have hm1 : mvToPolyX1 (1 : MvPolynomial (Fin 2) L') = 1 := by
    rw [show (1 : MvPolynomial (Fin 2) L') = monomial 0 1 from rfl, mvToPolyX1_monomial]; simp
  induction g using MvPolynomial.induction_on with
  | C c =>
    rw [show (C c : MvPolynomial (Fin 2) L') = monomial 0 c from rfl,
      mvToPolyX1_monomial, show monomial 0 c = C c from rfl, pderiv_C, hm0]; simp
  | add p q hp hq => rw [mvToPolyX1_add, map_add, map_add, mvToPolyX1_add, hp, hq]
  | mul_X p k hp =>
    rw [mvToPolyX1_mul_X, Polynomial.derivative_mul, hp, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, mvToPolyX1_add]
    fin_cases k
    · dsimp only
      change (mvToPolyX1 (pderiv 1 p) * if (0 : Fin 2) = 0 then Polynomial.C Polynomial.X else Polynomial.X) +
          mvToPolyX1 p * Polynomial.derivative (if (0 : Fin 2) = 0 then Polynomial.C Polynomial.X else Polynomial.X) =
        mvToPolyX1 (p * pderiv 1 (X 0)) + mvToPolyX1 (X 0 * pderiv 1 p)
      simp only [ite_true, Polynomial.derivative_C, map_zero, mul_zero, add_zero,
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), hm0, zero_add,
        show X (0 : Fin 2) * pderiv 1 p = pderiv 1 p * X 0 from mul_comm _ _,
        mvToPolyX1_mul_X]
    · dsimp only
      change (mvToPolyX1 (pderiv 1 p) * if (1 : Fin 2) = 0 then Polynomial.C Polynomial.X else Polynomial.X) +
          mvToPolyX1 p * Polynomial.derivative (if (1 : Fin 2) = 0 then Polynomial.C Polynomial.X else Polynomial.X) =
        mvToPolyX1 (p * pderiv 1 (X 1)) + mvToPolyX1 (X 1 * pderiv 1 p)
      rw [show X (1 : Fin 2) * pderiv 1 p = pderiv 1 p * X 1 from mul_comm _ _,
        mvToPolyX1_mul_X]
      simp only [if_neg (by decide : (1 : Fin 2) ≠ 0),
        Polynomial.derivative_X, mul_one, pderiv_X_self]
      ring

private lemma pderiv_X_pow' {L' : Type} [CommRing L'] (i j : Fin 2) (k : ℕ) :
    pderiv i (X j ^ k : MvPolynomial (Fin 2) L') =
      (k : MvPolynomial (Fin 2) L') * X j ^ (k - 1) * pderiv i (X j) := by
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]; ring

/-- Evaluate `g ∈ MvPolynomial (Fin 2) L'` on `(c + T, y)` up to order `2` in `L'⸨X⸩` to extract
the quadratic tangent-cone equation `g_XX(w) + 2 g_XY(w) α + g_YY(w) α^2 = 0`. -/
lemma taylor_order_two_of_node {L' : Type} [Field L'] [CharZero L']
    (g : MvPolynomial (Fin 2) L') (w : L' × L') (α : L')
    (hg0 : aeval ![w.1, w.2] g = 0)
    (hgX : aeval ![w.1, w.2] (pderiv 0 g) = 0)
    (hgY : aeval ![w.1, w.2] (pderiv 1 g) = 0)
    (x y : L'⸨X⸩)
    (hx : (x - HahnSeries.C w.1 - HahnSeries.single 1 1).orderTop ≥ 2)
    (hy : (y - HahnSeries.C w.2 - HahnSeries.single 1 α).orderTop ≥ 2)
    (hrel : aeval ![x, y] g = 0) :
    aeval ![w.1, w.2] (pderiv 0 (pderiv 0 g)) +
      2 * aeval ![w.1, w.2] (pderiv 0 (pderiv 1 g)) * α +
      aeval ![w.1, w.2] (pderiv 1 (pderiv 1 g)) * α ^ 2 = 0 := by
  let dx : L'⸨X⸩ := x - HahnSeries.C w.1
  let dy : L'⸨X⸩ := y - HahnSeries.C w.2
  have hdx1 : (dx : L'⸨X⸩).orderTop ≥ 1 := by
    have h1 : (HahnSeries.single (1 : ℤ) (1 : L')).orderTop ≥ 1 := by
      rw [HahnSeries.orderTop_single one_ne_zero]; rfl
    have h2 : (dx - HahnSeries.single 1 1).orderTop ≥ 1 := le_trans (by decide : (1 : WithTop ℤ) ≤ 2) hx
    have := le_trans (le_min h2 h1) HahnSeries.min_orderTop_le_orderTop_add
    simpa [sub_add_cancel] using this
  have hdy1 : (dy : L'⸨X⸩).orderTop ≥ 1 := by
    have h1 : (HahnSeries.single (1 : ℤ) α).orderTop ≥ 1 := by
      by_cases hα : α = 0
      · simp [hα]
      · rw [HahnSeries.orderTop_single hα]; rfl
    have h2 : (dy - HahnSeries.single 1 α).orderTop ≥ 1 := le_trans (by decide : (1 : WithTop ℤ) ≤ 2) hy
    have := le_trans (le_min h2 h1) HahnSeries.min_orderTop_le_orderTop_add
    simpa [sub_add_cancel] using this
  have hdx_c : dx.coeff 0 = 0 := by
    exact le_orderTop_iff.mp hdx1 0 (by decide)
  have hdx_1 : dx.coeff 1 = 1 := by
    have := le_orderTop_iff.mp hx 1 (by decide)
    simpa [dx, sub_eq_zero] using this
  have hdy_c : dy.coeff 0 = 0 := le_orderTop_iff.mp hdy1 0 (by decide)
  have hdy_1 : dy.coeff 1 = α := by
    have := le_orderTop_iff.mp hy 1 (by decide)
    simpa [dy, sub_eq_zero] using this
  -- Shift g by (X₀ ↦ X₀ + w.1, X₁ ↦ X₁ + w.2) to get h with h(dx, dy) = 0!
  let sh : MvPolynomial (Fin 2) L' →ₐ[L'] MvPolynomial (Fin 2) L' :=
    aeval ![X 0 + C w.1, X 1 + C w.2]
  let h : MvPolynomial (Fin 2) L' := sh g
  have hdx_eq : x = dx + HahnSeries.C w.1 := by dsimp [dx]; abel
  have hdy_eq : y = dy + HahnSeries.C w.2 := by dsimp [dy]; abel
  have hh_ev : aeval ![dx, dy] h = 0 := by
    rw [← hrel]; dsimp only [h, sh]
    have hcomp : (aeval ![dx, dy]).comp (aeval ![X 0 + C w.1, X 1 + C w.2] :
        MvPolynomial (Fin 2) L' →ₐ[L'] MvPolynomial (Fin 2) L') = aeval ![x, y] := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · simp [hdx_eq, LaurentSeries.algebraMap_apply]
      · simp [hdy_eq, LaurentSeries.algebraMap_apply]
    exact DFunLike.congr_fun hcomp g
  have hc0 : h.coeff 0 = 0 := by
    have : aeval ![(0 : L'), 0] h = h.coeff 0 := by
      rw [MvPolynomial.as_sum h, map_sum]
      rw [Finset.sum_eq_single 0 (fun m _ hne => by
        rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        by_cases h0 : m 0 = 0
        · have h1 : m 1 ≠ 0 := fun h1 => hne (Finsupp.ext fun i => by fin_cases i <;> assumption)
          simp [h1]
        · simp [h0]) (fun hn => by simp [notMem_support_iff.mp hn])]
      simp
    rw [← this]; dsimp only [h, sh]
    have hcomp : (aeval ![(0 : L'), 0]).comp (aeval ![X 0 + C w.1, X 1 + C w.2] :
        MvPolynomial (Fin 2) L' →ₐ[L'] MvPolynomial (Fin 2) L') = aeval ![w.1, w.2] := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
    exact (DFunLike.congr_fun hcomp g).trans hg0
  have hpd_sh (i : Fin 2) (f : MvPolynomial (Fin 2) L') : pderiv i (sh f) = sh (pderiv i f) := by
    induction f using MvPolynomial.induction_on with
    | C c => simp [sh]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p k hp =>
      rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp]
      fin_cases k <;> fin_cases i <;> simp [sh, pderiv_X_self, pderiv_X_of_ne]
  have hcoeff_single (i : Fin 2) : h.coeff (Finsupp.single i 1) = aeval ![w.1, w.2] (pderiv i g) := by
    have h1 : aeval ![(0 : L'), 0] (pderiv i h) = h.coeff (Finsupp.single i 1) := by
      conv_lhs => rw [MvPolynomial.as_sum h, map_sum, map_sum]
      rw [Finset.sum_eq_single (Finsupp.single i 1)
        (fun m _ hne => by
          rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
          fin_cases i
          · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl] at *
            rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul,
              Derivation.leibniz, pderiv_X_pow', pderiv_X_pow', pderiv_X_self,
              pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, smul_eq_mul,
              mul_one, mul_zero, mul_zero, zero_add, map_mul, map_mul, map_mul, map_pow, map_pow, map_natCast,
              aeval_C, aeval_X, aeval_X]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            by_cases hm0 : m 0 = 1
            · have hm1 : m 1 ≠ 0 := fun hz => hne (Finsupp.ext fun j => by fin_cases j <;> simp [hm0, hz])
              simp [hm0, zero_pow hm1]
            · by_cases hm00 : m 0 = 0
              · simp [hm00]
              · simp [zero_pow (by omega : m 0 - 1 ≠ 0)]
          · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl] at *
            rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul,
              Derivation.leibniz, pderiv_X_pow', pderiv_X_pow', pderiv_X_self,
              pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), smul_eq_mul, smul_eq_mul,
              mul_one, mul_zero, mul_zero, add_zero, map_mul, map_mul, map_mul, map_pow, map_pow, map_natCast,
              aeval_C, aeval_X, aeval_X]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            by_cases hm1 : m 1 = 1
            · have hm0 : m 0 ≠ 0 := fun hz => hne (Finsupp.ext fun j => by fin_cases j <;> simp [hm1, hz])
              simp [hm1, zero_pow hm0]
            · by_cases hm10 : m 1 = 0
              · simp [hm10]
              · simp [zero_pow (by omega : m 1 - 1 ≠ 0)])
        (fun hn => by simp [notMem_support_iff.mp hn])]
      fin_cases i <;> simp [monomial_eq, pderiv_X_self]
    rw [← h1, hpd_sh]
    have hcomp : (aeval ![(0 : L'), 0]).comp sh = aeval ![w.1, w.2] := by
      apply MvPolynomial.algHom_ext; intro j; fin_cases j <;> simp [sh]
    exact DFunLike.congr_fun hcomp (pderiv i g)
  have hcoeff2 (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = 2) :
      (if m 0 = 2 then (2 : L') * h.coeff m
       else if m 0 = 1 then h.coeff m
       else (2 : L') * h.coeff m) =
        aeval ![w.1, w.2] (pderiv (if m 0 = 0 then 1 else 0) (pderiv (if m 1 = 0 then 0 else 1) g)) := by
    have h0_ev : aeval ![(0 : L'), 0] (pderiv (if m 0 = 0 then 1 else 0) (pderiv (if m 1 = 0 then 0 else 1) h)) =
        (if m 0 = 2 then (2 : L') * h.coeff m else if m 0 = 1 then h.coeff m else (2 : L') * h.coeff m) := by
      conv_lhs => rw [MvPolynomial.as_sum h, map_sum, map_sum, map_sum]
      rw [Finset.sum_eq_single m
        (fun k _ hne => by
          rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
          by_cases h2 : m 0 = 2
          · have h1 : m 1 = 0 := by omega
            simp only [h2, h1, ite_eq_right (by decide : (2 : ℕ) ≠ 0), ite_eq_left rfl,
              Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul, pderiv_X_pow',
              pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero,
              map_mul, map_pow, map_natCast, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
            by_cases hk0 : k 0 = 2
            · have hk1 : k 1 ≠ 0 := fun hz => hne (Finsupp.ext fun j => by fin_cases j <;> dsimp <;> omega)
              simp [hk0, zero_pow hk1]
            · by_cases hk0l : k 0 < 2
              · interval_cases k 0 <;> simp
              · simp [zero_pow (by omega : k 0 - 1 - 1 ≠ 0)]
          · by_cases h1 : m 0 = 1
            · have hm1 : m 1 = 1 := by omega
              simp only [h1, hm1, ite_eq_right one_ne_zero,
                Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul, pderiv_X_pow',
                pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
                pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_one, mul_zero,
                map_mul, map_pow, map_natCast, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
              by_cases hk0 : k 0 = 1
              · have hk1 : k 1 ≠ 1 := fun hz => hne (Finsupp.ext fun j => by fin_cases j <;> dsimp <;> omega)
                by_cases hk10 : k 1 = 0
                · simp [hk0, hk10]
                · simp [hk0, zero_pow (by omega : k 1 - 1 ≠ 0)]
              · by_cases hk00 : k 0 = 0
                · simp [hk00]
                · simp [zero_pow (by omega : k 0 - 1 ≠ 0)]
            · have h0 : m 0 = 0 := by omega
              have hm1 : m 1 = 2 := by omega
              simp only [h0, hm1, ite_eq_left rfl, ite_eq_right (by decide : (2 : ℕ) ≠ 0),
                Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul, pderiv_X_pow',
                pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_one, mul_zero,
                map_mul, map_pow, map_natCast, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
              by_cases hk1 : k 1 = 2
              · have hk0 : k 0 ≠ 0 := fun hz => hne (Finsupp.ext fun j => by fin_cases j <;> dsimp <;> omega)
                simp [hk1, zero_pow hk0]
              · by_cases hk1l : k 1 < 2
                · interval_cases k 1 <;> simp
                · simp [zero_pow (by omega : k 1 - 1 - 1 ≠ 0)])
        (fun hn => by simp [notMem_support_iff.mp hn])]
      by_cases h2 : m 0 = 2
      · have h1 : m 1 = 0 := by omega
        simp [h2, h1, monomial_eq, pderiv_X_pow', pderiv_X_self, mul_comm]
      · by_cases h1 : m 0 = 1
        · have hm1 : m 1 = 1 := by omega
          simp [h1, hm1, monomial_eq, pderiv_X_pow', pderiv_X_self, pderiv_X_of_ne]
        · have h0 : m 0 = 0 := by omega
          have hm1 : m 1 = 2 := by omega
          simp [h0, hm1, monomial_eq, pderiv_X_pow', pderiv_X_self, mul_comm]
    rw [← h0_ev, hpd_sh, hpd_sh]
    have hcomp : (aeval ![(0 : L'), 0]).comp sh = aeval ![w.1, w.2] := by
      apply MvPolynomial.algHom_ext; intro j; fin_cases j <;> simp [sh]
    exact DFunLike.congr_fun hcomp _
  -- Extract coefficient of X^2 from aeval ![dx, dy] h = 0!
  have hc2 := congrArg (fun s : L'⸨X⸩ => s.coeff 2) hh_ev
  rw [HahnSeries.coeff_zero, MvPolynomial.as_sum h, map_sum, HahnSeries.coeff_sum] at hc2
  have hterm (m : Fin 2 →₀ ℕ) : (aeval ![dx, dy] (monomial m (h.coeff m))).coeff 2 =
      if m 0 = 2 ∧ m 1 = 0 then h.coeff m
      else if m 0 = 1 ∧ m 1 = 1 then h.coeff m * α
      else if m 0 = 0 ∧ m 1 = 2 then h.coeff m * α ^ 2
      else 0 := by
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
    have hord_pow (z : L'⸨X⸩) (hz : z.orderTop ≥ 1) (d : ℕ) : (z ^ d).orderTop ≥ (d : ℤ) := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [pow_succ]; exact le_trans (by push_cast; rfl) (by
          rw [HahnSeries.orderTop_mul]; exact add_le_add ih hz)
    by_cases hsum3 : 3 ≤ m 0 + m 1
    · have hge3 : (3 : WithTop ℤ) ≤ (dx ^ m 0 * dy ^ m 1).orderTop :=
        calc (3 : WithTop ℤ)
            = ((3 : ℤ) : WithTop ℤ) := rfl
          _ ≤ (((m 0 : ℤ) + (m 1 : ℤ)) : WithTop ℤ) := WithTop.coe_le_coe.mpr (by dsimp only; omega)
          _ = ((m 0 : ℤ) : WithTop ℤ) + ((m 1 : ℤ) : WithTop ℤ) := WithTop.coe_add _ _
          _ ≤ (dx ^ m 0).orderTop + (dy ^ m 1).orderTop := add_le_add (hord_pow dx hdx1 (m 0)) (hord_pow dy hdy1 (m 1))
          _ = (dx ^ m 0 * dy ^ m 1).orderTop := (HahnSeries.orderTop_mul _ _).symm
      have : (dx ^ m 0 * dy ^ m 1).coeff 2 = 0 := le_orderTop_iff.mp hge3 2 (by decide)
      rw [this, mul_zero]
      split_ifs with ha hb hc <;> try omega
      rfl
    · have h0_le : m 0 ≤ 2 := by omega
      have h1_le : m 1 ≤ 2 := by omega
      interval_cases hm0 : m 0 <;> interval_cases hm1 : m 1
      · have h0 : h.coeff m = 0 := by
          have : m = 0 := Finsupp.ext fun i => by fin_cases i <;> assumption
          rw [this, hc0]
        simp [h0]
      · have h0 : h.coeff m = 0 := by
          have : m = Finsupp.single 1 1 := Finsupp.ext fun i => by fin_cases i <;> simp [hm0, hm1]
          rw [this, hcoeff_single 1, hgY]
        simp [h0]
      · have hdy2 : (dy ^ 2).coeff 2 = α ^ 2 := by
          have hsub : (dy - HahnSeries.single 1 α).orderTop ≥ 2 := hy
          have hsα : (1 : WithTop ℤ) ≤ (HahnSeries.single (1 : ℤ) α).orderTop := by
            by_cases hα : α = 0
            · simp [hα]
            · rw [HahnSeries.orderTop_single hα]; rfl
          have h1 : (dy ^ 2 - (HahnSeries.single 1 α) ^ 2).orderTop ≥ 3 := by
            rw [show dy ^ 2 - (HahnSeries.single 1 α) ^ 2 = (dy - HahnSeries.single 1 α) * (dy + HahnSeries.single 1 α) by ring,
              HahnSeries.orderTop_mul]
            exact add_le_add hsub (le_trans (le_min hdy1 hsα) HahnSeries.min_orderTop_le_orderTop_add)
          have h0 : (dy ^ 2 - (HahnSeries.single 1 α) ^ 2).coeff 2 = 0 := le_orderTop_iff.mp h1 2 (by decide)
          rw [HahnSeries.coeff_sub, sub_eq_zero] at h0
          rw [h0, HahnSeries.single_pow, nsmul_eq_mul, mul_one,
            show ((2 : ℕ) : ℤ) = 2 by norm_num, HahnSeries.coeff_single_same]
        simp [hdy2, smul_eq_mul]
      · have h0 : h.coeff m = 0 := by
          have : m = Finsupp.single 0 1 := Finsupp.ext fun i => by fin_cases i <;> simp [hm0, hm1]
          rw [this, hcoeff_single 0, hgX]
        simp [h0]
      · have hdxy : (dx * dy).coeff 2 = α := by
          have h1 : (dx * dy - HahnSeries.single 1 1 * HahnSeries.single 1 α).orderTop ≥ 3 := by
            rw [show dx * dy - HahnSeries.single 1 1 * HahnSeries.single 1 α =
              (dx - HahnSeries.single 1 1) * dy + HahnSeries.single 1 1 * (dy - HahnSeries.single 1 α) by ring]
            refine le_trans (le_min ?_ ?_) HahnSeries.min_orderTop_le_orderTop_add
            · rw [HahnSeries.orderTop_mul]; exact add_le_add hx hdy1
            · rw [HahnSeries.orderTop_mul]
              have hs1 : (1 : WithTop ℤ) ≤ (HahnSeries.single (1 : ℤ) (1 : L')).orderTop := by
                rw [HahnSeries.orderTop_single one_ne_zero]; rfl
              exact add_le_add hs1 hy
          have h0 : (dx * dy - HahnSeries.single 1 1 * HahnSeries.single 1 α).coeff 2 = 0 := le_orderTop_iff.mp h1 2 (by decide)
          rw [HahnSeries.coeff_sub, sub_eq_zero] at h0
          rw [h0, HahnSeries.single_mul_single, one_mul, show (1 : ℤ) + 1 = 2 by norm_num, HahnSeries.coeff_single_same]
        simp [hdxy, smul_eq_mul]
      · omega
      · have hdx2 : (dx ^ 2).coeff 2 = 1 := by
          have hs1 : (1 : WithTop ℤ) ≤ (HahnSeries.single (1 : ℤ) (1 : L')).orderTop := by
            rw [HahnSeries.orderTop_single one_ne_zero]; rfl
          have h1 : (dx ^ 2 - (HahnSeries.single 1 1) ^ 2).orderTop ≥ 3 := by
            rw [show dx ^ 2 - (HahnSeries.single 1 1) ^ 2 = (dx - HahnSeries.single 1 1) * (dx + HahnSeries.single 1 1) by ring,
              HahnSeries.orderTop_mul]
            exact add_le_add hx (le_trans (le_min hdx1 hs1) HahnSeries.min_orderTop_le_orderTop_add)
          have h0 : (dx ^ 2 - (HahnSeries.single 1 1) ^ 2).coeff 2 = 0 := le_orderTop_iff.mp h1 2 (by decide)
          rw [HahnSeries.coeff_sub, sub_eq_zero] at h0
          rw [h0, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow,
            show ((2 : ℕ) : ℤ) = 2 by norm_num, HahnSeries.coeff_single_same]
        simp [hdx2, smul_eq_mul]
      · omega
      · omega
  simp_rw [hterm] at hc2
  have hc_xx : (2 : L') * h.coeff (Finsupp.single 0 2) = aeval ![w.1, w.2] (pderiv 0 (pderiv 0 g)) := by
    simpa using hcoeff2 (Finsupp.single 0 2) (by simp)
  have hc_xy : h.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = aeval ![w.1, w.2] (pderiv 0 (pderiv 1 g)) := by
    have := hcoeff2 (Finsupp.single 0 1 + Finsupp.single 1 1) (by simp)
    rw [Finsupp.add_apply, Finsupp.add_apply] at this
    simpa using this
  have hc_yy : (2 : L') * h.coeff (Finsupp.single 1 2) = aeval ![w.1, w.2] (pderiv 1 (pderiv 1 g)) := by
    simpa using hcoeff2 (Finsupp.single 1 2) (by simp)
  have hsum_3 : ∑ m ∈ h.support,
      (if m 0 = 2 ∧ m 1 = 0 then h.coeff m
       else if m 0 = 1 ∧ m 1 = 1 then h.coeff m * α
       else if m 0 = 0 ∧ m 1 = 2 then h.coeff m * α ^ 2
       else 0) =
      h.coeff (Finsupp.single 0 2) +
        h.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) * α +
        h.coeff (Finsupp.single 1 2) * α ^ 2 := by
    let S3 : Finset (Fin 2 →₀ ℕ) :=
      {Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 2}
    let F3 (m : Fin 2 →₀ ℕ) : L' :=
      if m 0 = 2 ∧ m 1 = 0 then h.coeff m
      else if m 0 = 1 ∧ m 1 = 1 then h.coeff m * α
      else if m 0 = 0 ∧ m 1 = 2 then h.coeff m * α ^ 2
      else 0
    have h1 : ∑ m ∈ h.support, F3 m = ∑ m ∈ h.support ∪ S3, F3 m :=
      Finset.sum_subset Finset.subset_union_left
        (fun m _ hm => by dsimp only [F3]; split_ifs <;> simp [notMem_support_iff.mp hm])
    have h2 : ∑ m ∈ S3, F3 m = ∑ m ∈ h.support ∪ S3, F3 m :=
      Finset.sum_subset Finset.subset_union_right
        (fun m _ hm => by
          simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          dsimp only [F3]; split_ifs with ha hb hc
          · exact (hm.1 (Finsupp.ext fun i => by fin_cases i <;> simp [ha.1, ha.2])).elim
          · exact (hm.2.1 (Finsupp.ext fun i => by fin_cases i <;> simp [hb.1, hb.2])).elim
          · exact (hm.2.2 (Finsupp.ext fun i => by fin_cases i <;> simp [hc.1, hc.2])).elim
          · rfl)
    change ∑ m ∈ h.support, F3 m = _
    rw [h1, ← h2]
    dsimp only [S3, F3]
    rw [Finset.sum_insert (by simp [Finsupp.ext_iff]), Finset.sum_insert (by simp [Finsupp.ext_iff]),
      Finset.sum_singleton]
    simp; ring
  rw [hsum_3] at hc2
  linear_combination 2 * hc2 - hc_xx - 2 * α * hc_xy - α ^ 2 * hc_yy

end Conjectures.CenterManuscripts.NodeAlg
