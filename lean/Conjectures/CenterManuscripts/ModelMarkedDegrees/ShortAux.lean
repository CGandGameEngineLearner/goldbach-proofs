import Conjectures.CenterManuscripts.ModelMarkedDegrees.MarkedCore
noncomputable section

namespace Conjectures.CenterManuscripts.ModelPaddedExistenceToWeierstrass

open Conjectures.CenterManuscripts.ModelPaddedExistenceCore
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

end Conjectures.CenterManuscripts.ModelPaddedExistenceToWeierstrass
