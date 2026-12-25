import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.ReflLead2

/-!
Lemma reflection24, both directions.

Notation: `sq p = p(A^2, B^2, C^2)`, `k = 2 d + 2`.
* `refl_forward` : for every word, the degree `k` part of entry 13 is `A C sq p` and the
  degree `k+1` part of entry 23 is `A sq q`, with `p, q` homogeneous of degrees `d, d+1`.
* `refl_reverse` : if all coefficients of `p, q` are divisible by `2^(2k+1)` and `q(1,0,0) = 0`,
  some word realizes them, is the identity modulo `m^k`, and has no degree `k` part in entry 23.
-/

namespace SurfaceCore

open MvPolynomial Matrix

noncomputable section

/-- `p(A^2, B^2, C^2)`. -/
def sq : P3 →ₐ[ℤ] P3 := aeval (![X 0 ^ 2, X 1 ^ 2, X 2 ^ 2] : Fin 3 → P3)

theorem fin3_prod {M : Type*} [CommMonoid M] (f : Fin 3 → M) : ∏ i, f i = f 0 * f 1 * f 2 :=
  Fin.prod_univ_three f

theorem sq_monomial (t : Fin 3 →₀ ℕ) (c : ℤ) : sq (monomial t c) = monomial (2 • t) c := by
  rw [sq, aeval_monomial, Finsupp.prod_fintype _ _ (fun i => by simp), monomial_eq,
    Finsupp.prod_fintype _ _ (fun i => by simp)]
  simp only [fin3_prod, Finsupp.smul_apply, smul_eq_mul, algebraMap_int_eq, eq_intCast]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, ← pow_mul]

theorem msq_expand (o : Fin 3 →₀ ℕ) (p : P3) :
    monomial o 1 * sq p = ∑ t ∈ p.support, monomial (o + 2 • t) (p.coeff t) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [sq_monomial, monomial_mul_monomial, one_mul]

theorem deg_of_mem {p : P3} {n : ℕ} (hp : p.IsHomogeneous n) {s : Fin 3 →₀ ℕ}
    (hs : s ∈ p.support) : s.degree = n := by
  by_contra h
  exact (MvPolynomial.mem_support_iff.mp hs) (hp.coeff_eq_zero h)

theorem deg3 (s : Fin 3 →₀ ℕ) : s.degree = s 0 + s 1 + s 2 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]

/-- Halving the exponents. -/
def half (s : Fin 3 →₀ ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => s i / 2)

@[simp] theorem half_apply (s : Fin 3 →₀ ℕ) (i : Fin 3) : half s i = s i / 2 := by
  simp [half]

theorem split_parity (h : P3) (o : Fin 3 →₀ ℕ) (d : ℕ) (hh : h.IsHomogeneous (2 * d + o.degree))
    (hpar : ∀ s ∈ h.support, ∀ i, s i % 2 = o i) :
    ∃ p : P3, p.IsHomogeneous d ∧ h = monomial o 1 * sq p := by
  refine ⟨∑ s ∈ h.support, monomial (half s) (h.coeff s), ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ (fun s hs => isHomogeneous_monomial _ ?_)
    have h1 := deg_of_mem hh hs
    have h2 := hpar s hs
    rw [deg3] at h1 ⊢
    rw [deg3] at h1
    have a0 := h2 0
    have a1 := h2 1
    have a2 := h2 2
    simp only [half_apply]
    omega
  · conv_lhs => rw [h.as_sum]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have e : o + 2 • half s = s := by
      refine Finsupp.ext (fun i => ?_)
      have := hpar s hs i
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, smul_eq_mul, half_apply]
      omega
    rw [sq_monomial, monomial_mul_monomial, one_mul, e]

/-- The exponent `(1,0,1)`. -/
def o13 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1

/-- The exponent `(1,0,0)`. -/
def o23 : Fin 3 →₀ ℕ := Finsupp.single 0 1

theorem X0X2 : (X 0 * X 2 : P3) = monomial o13 1 := by
  rw [o13, X, X, monomial_mul_monomial, one_mul]

theorem X0' : (X 0 : P3) = monomial o23 1 := rfl

theorem refl_forward (d : ℕ) (w : List (Fin 3)) :
    ∃ p q : P3, p.IsHomogeneous d ∧ q.IsHomogeneous (d + 1) ∧
      homogeneousComponent (2 * d + 2) (wmat w 0 2) = X 0 * X 2 * sq p ∧
      homogeneousComponent (2 * d + 3) (wmat w 1 2) = X 0 * sq q := by
  obtain ⟨p, hp, ep⟩ := split_parity (homogeneousComponent (2 * d + 2) (wmat w 0 2)) o13 d
    (by
      have : 2 * d + o13.degree = 2 * d + 2 := by simp [o13, deg3]
      rw [this]; exact homogeneousComponent_isHomogeneous _ _)
    (by
      intro s hs i
      rw [support_homogeneousComponent, Finset.mem_filter] at hs
      have hpar := parity13 w s (MvPolynomial.mem_support_iff.mp hs.1)
      have hd := hs.2
      rw [deg3] at hd
      fin_cases i <;> simp [o13] <;> omega)
  obtain ⟨q, hq, eq⟩ := split_parity (homogeneousComponent (2 * d + 3) (wmat w 1 2)) o23 (d + 1)
    (by
      have : 2 * (d + 1) + o23.degree = 2 * d + 3 := by simp [o23, deg3]; ring
      rw [this]; exact homogeneousComponent_isHomogeneous _ _)
    (by
      intro s hs i
      rw [support_homogeneousComponent, Finset.mem_filter] at hs
      have hpar := parity23 w s (MvPolynomial.mem_support_iff.mp hs.1)
      have hd := hs.2
      rw [deg3] at hd
      fin_cases i <;> simp [o23] <;> omega)
  exact ⟨p, q, hp, hq, by rw [ep, X0X2], by rw [eq, X0']⟩

end

end SurfaceCore
