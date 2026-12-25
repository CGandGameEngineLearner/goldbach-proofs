import Mathlib
import Conjectures.CenterManuscripts.QuinticCompleteFamily.Pin
import Conjectures.CenterManuscripts.QuinticCompleteFamily.JetX
import Conjectures.CenterManuscripts.QuinticCompleteFamily.Quad

/-! The subalgebra A' of B cut out by the second order conditions at the two branches,
the projections between jet levels, and the jets of the points attached to a parameter. -/

open Polynomial

namespace QCF
noncomputable section

/-- the input condition -/
def Psi (v1 v2 : ℚ[X]) : ℚ := -34 * v2.coeff 0 + 272 * v1.coeff 0 - 4624 * v1.coeff 1

def lin {k : ℕ} (Qs : List (MvPolynomial (Fin k) ℤ)) (v1 v2 : ℚ[X]) : Prop :=
  (∀ q ∈ Qs, Phi q v1 = 0) ∧ Psi v1 v2 = 0

theorem lin_zero {k : ℕ} (Qs : List (MvPolynomial (Fin k) ℤ)) : lin Qs 0 0 :=
  ⟨fun q _ => Phi_zero q, by simp [Psi]⟩

theorem lin_add {k : ℕ} (Qs : List (MvPolynomial (Fin k) ℤ)) (v1 v2 w1 w2 : ℚ[X])
    (hv : lin Qs v1 v2) (hw : lin Qs w1 w2) : lin Qs (v1 + w1) (v2 + w2) := by
  refine ⟨fun q hq => by rw [Phi_add, hv.1 q hq, hw.1 q hq, add_zero], ?_⟩
  have := hv.2; have := hw.2
  simp only [Psi, coeff_add] at *; linarith

theorem lin_smul {k : ℕ} (Qs : List (MvPolynomial (Fin k) ℤ)) (c : ℚ) (v1 v2 : ℚ[X])
    (hv : lin Qs v1 v2) : lin Qs (C c * v1) (C c * v2) := by
  refine ⟨fun q hq => by rw [Phi_smul, hv.1 q hq, mul_zero], ?_⟩
  have := hv.2
  simp only [Psi, coeff_C_mul] at *
  linear_combination c * this

def good {k : ℕ} (Qs : List (MvPolynomial (Fin k) ℤ)) (b : BB k) : Prop :=
  ∃ (g : ℚ) (v1 v2 : ℚ[X]), v1.natDegree < dd k ∧ v2.natDegree < dd k ∧ lin Qs v1 v2 ∧
    rL k 3 b = mkN (Jl k) 3 (C g + Jl k ^ 2 * v1) ∧ rJ k 3 b = mkN (Jq k) 3 (C g + Jq k ^ 2 * v2)

theorem jet_mul (P : ℚ[X]) (g1 g2 : ℚ) (v1 v2 : ℚ[X]) :
    mkN P 3 (C g1 + P ^ 2 * v1) * mkN P 3 (C g2 + P ^ 2 * v2) =
      mkN P 3 (C (g1 * g2) + P ^ 2 * (C g1 * v2 + C g2 * v1)) := by
  rw [← map_mul, mkN_eq_iff]
  exact ⟨P * v1 * v2, by rw [C_mul]; ring⟩

theorem deg_mix (d : ℕ) (g1 g2 : ℚ) (v1 v2 : ℚ[X]) (h1 : v1.natDegree < d) (h2 : v2.natDegree < d) :
    (C g1 * v2 + C g2 * v1).natDegree < d :=
  lt_of_le_of_lt (natDegree_add_le _ _)
    (max_lt (lt_of_le_of_lt (natDegree_C_mul_le _ _) h2) (lt_of_le_of_lt (natDegree_C_mul_le _ _) h1))

theorem good_mul {k : ℕ} (Qs : List (MvPolynomial (Fin k) ℤ)) (a b : BB k) (ha : good Qs a)
    (hb : good Qs b) : good Qs (a * b) := by
  obtain ⟨g1, v1, w1, d1, e1, l1, ra, sa⟩ := ha
  obtain ⟨g2, v2, w2, d2, e2, l2, rb, sb⟩ := hb
  refine ⟨g1 * g2, C g1 * v2 + C g2 * v1, C g1 * w2 + C g2 * w1, deg_mix _ _ _ _ _ d1 d2,
    deg_mix _ _ _ _ _ e1 e2, lin_add Qs _ _ _ _ (lin_smul Qs _ _ _ l2) (lin_smul Qs _ _ _ l1), ?_, ?_⟩
  · rw [map_mul, ra, rb, jet_mul]
  · rw [map_mul, sa, sb, jet_mul]

theorem good_add {k : ℕ} (Qs : List (MvPolynomial (Fin k) ℤ)) (a b : BB k) (ha : good Qs a)
    (hb : good Qs b) : good Qs (a + b) := by
  obtain ⟨g1, v1, w1, d1, e1, l1, ra, sa⟩ := ha
  obtain ⟨g2, v2, w2, d2, e2, l2, rb, sb⟩ := hb
  refine ⟨g1 + g2, v1 + v2, w1 + w2, lt_of_le_of_lt (natDegree_add_le _ _) (max_lt d1 d2),
    lt_of_le_of_lt (natDegree_add_le _ _) (max_lt e1 e2), lin_add Qs _ _ _ _ l1 l2, ?_, ?_⟩
  · rw [map_add, ra, rb, ← map_add, C_add]; congr 1; ring
  · rw [map_add, sa, sb, ← map_add, C_add]; congr 1; ring

theorem good_int {k : ℕ} (Qs : List (MvPolynomial (Fin k) ℤ)) (r : ℤ) :
    good Qs (algebraMap ℤ (BB k) r) := by
  refine ⟨r, 0, 0, by rw [natDegree_zero]; exact dd_pos k, by rw [natDegree_zero]; exact dd_pos k,
    lin_zero Qs, ?_, ?_⟩ <;> simp

def Ap {k : ℕ} (Qs : List (MvPolynomial (Fin k) ℤ)) : Subalgebra ℤ (BB k) :=
  { carrier := {b | good Qs b}
    mul_mem' := fun {a b} ha hb => good_mul Qs a b ha hb, add_mem' := fun {a b} ha hb => good_add Qs a b ha hb
    algebraMap_mem' := fun r => good_int Qs r }

theorem mem_Ap {k : ℕ} (Qs : List (MvPolynomial (Fin k) ℤ)) (b : BB k) : b ∈ Ap Qs ↔ good Qs b :=
  Iff.rfl

/-! projections between jet levels -/

theorem span_le (P : ℚ[X]) {N M : ℕ} (h : M ≤ N) : Ideal.span {P ^ N} ≤ Ideal.span {P ^ M} :=
  Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ h)

def prj (P : ℚ[X]) {N M : ℕ} (h : M ≤ N) : EN P N →+* EN P M := Ideal.Quotient.factor (span_le P h)

theorem prj_mk (P : ℚ[X]) {N M : ℕ} (h : M ≤ N) (p : ℚ[X]) : prj P h (mkN P N p) = mkN P M p :=
  Ideal.Quotient.factor_mk _ _

theorem prj_rho (k : ℕ) (P : ℚ[X]) (hP : IsCoprime (rho0 (FA k)) P) {N M : ℕ} (h : M ≤ N)
    (b : BB k) : prj P h (rhoP k P hP N b) = rhoP k P hP M b := by
  have : (prj P h).comp (rhoP k P hP N) = rhoP k P hP M := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (FA k))
    ext a
    · simp
    · simp only [RingHom.coe_comp, Function.comp_apply, rhoP_alg, prj_mk]
  exact congrArg (fun f => f b) this

theorem lift23 (P : ℚ[X]) (z : EN P 3) (L : ℚ[X]) (h : prj P (by norm_num : 2 ≤ 3) z = mkN P 2 (1 + P * L)) :
    ∃ M, z = mkN P 3 (1 + P * L + P ^ 2 * M) := by
  obtain ⟨p, rfl⟩ := mkN_surj P 3 z
  rw [prj_mk, mkN_eq_iff] at h
  obtain ⟨M, hM⟩ := h
  exact ⟨M, by rw [← hM]; ring_nf⟩

/-! the jets of the unit G prod F_i^(n_i) -/

def uU (k : ℕ) (n : Fin k → ℤ) : (BB k)ˣ := gU k * ∏ i, fU k i ^ n i

theorem uU_form (k : ℕ) (n : Fin k → ℤ) : ((uU k n : (BB k)ˣ) : BB k) =
    ((1 : ℤ) : BB k) * 2 ^ 0 * ((gU k ^ (1 : ℤ) * ∏ i, fU k i ^ n i : (BB k)ˣ) : BB k) := by
  simp [uU]

theorem Lq_one (k : ℕ) (n : Fin k → ℤ) : Lq k 1 n = C (3 / 8) * Mq n := by
  rw [Lq, Mq, mul_add, Finset.mul_sum]
  congr 1
  · rw [← C_mul]; norm_num
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [C_mul]; ring

theorem rL3_uU (k : ℕ) (n : Fin k → ℤ) : ∃ M, rL k 3 (uU k n) =
    mkN (Jl k) 3 (1 + Jl k * Lq k 1 n + Jl k ^ 2 * M) := by
  apply lift23
  rw [prj_rho, uU_form, rL_unit, ev]
  congr 1; simp

theorem rJ3_uU (k : ℕ) (n : Fin k → ℤ) :
    rJ k 3 (uU k n) = mkN (Jq k) 3 (C 2 + Jq k ^ 2 * C (-9)) := by
  rw [uU_form, rJ_unit k 3 le_rfl, zpow_one, ← unit_val, rJ_gU k 3 le_rfl]
  simp only [Int.cast_one, pow_zero, mul_one, one_mul]
  congr 1; rw [C_neg]; ring

def V1 {k : ℕ} (n : Fin k → ℤ) : ℚ[X] := C (-9 / 1088) * Mq n ^ 2

def V2 (e : ℕ) : ℚ[X] := C (-9 * (1 + 17 * (e : ℚ)) / 34)

theorem jets_x (k : ℕ) (n : Fin k → ℤ) (xb : BB k) (e : ℕ)
    (heq : (uU k n : BB k) * (7 + 17 * xb) =
      ((uU k n : BB k) - 1) ^ 2 * ((uU k n : BB k) - 2) * (1 + 17 * (e : BB k) * ((uU k n : BB k) - 1))) :
    rL k 3 xb = mkN (Jl k) 3 (C (-7 / 17) + Jl k ^ 2 * V1 n) ∧
      rJ k 3 xb = mkN (Jq k) 3 (C (-7 / 17) + Jq k ^ 2 * V2 e) := by
  obtain ⟨M, hM⟩ := rL3_uU k n
  constructor
  · rw [x_of _ _ xb _ (jetx_one _ _ _ _ e _ _ hM heq)]
    congr 1
    rw [V1, Lq_one]
    apply Polynomial.funext; intro t; simp; ring
  · rw [x_of _ _ xb _ (jetx_two _ _ _ _ e _ (rJ3_uU k n) heq)]
    congr 1
    rw [V2]
    apply Polynomial.funext; intro t; simp; ring

theorem jets_y (k : ℕ) (n : Fin k → ℤ) (yb : BB k)
    (heq : (uU k n : BB k) * (14 + 17 * yb) = ((uU k n : BB k) - 1) ^ 3 * ((uU k n : BB k) - 2) ^ 2) :
    rL k 3 yb = mkN (Jl k) 3 (C (-14 / 17) + Jl k ^ 2 * 0) ∧
      rJ k 3 yb = mkN (Jq k) 3 (C (-14 / 17) + Jq k ^ 2 * 0) := by
  obtain ⟨M, hM⟩ := rL3_uU k n
  exact ⟨y_of _ _ yb (jety_one _ _ _ _ _ _ hM heq), y_of _ _ yb (jety_two _ _ _ _ _ (rJ3_uU k n) heq)⟩

theorem V1_natDeg {k : ℕ} (n : Fin k → ℤ) : (V1 n).natDegree < dd k :=
  lt_of_le_of_lt (natDegree_C_mul_le _ _) (Mq_natDeg n)

theorem V2_natDeg (k e : ℕ) : (V2 e).natDegree < dd k := by
  rw [V2, natDegree_C]; exact dd_pos k

theorem lin_iff {k : ℕ} (Qs : List (MvPolynomial (Fin (k + 1)) ℤ)) (hQ : ∀ q ∈ Qs, q.totalDegree ≤ 2)
    (n : Fin (k + 1) → ℤ) (e : ℕ) :
    lin Qs (V1 n) (V2 e) ↔ (∀ q ∈ Qs, MvPolynomial.eval n q = 0) ∧ n 0 = (e : ℤ) := by
  have hP : ∀ q ∈ Qs, Phi q (V1 n) = (-9 / 1088) * ((MvPolynomial.eval n q : ℤ) : ℚ) := by
    intro q hq; rw [V1, Phi_smul, Phi_Mq q (hQ q hq)]
  have hS : Psi (V1 n) (V2 e) = 153 * ((e : ℚ) - (n 0 : ℚ)) := by
    rw [Psi, V1, V2, coeff_C_mul, coeff_C_mul, Mq_coeff0, Mq_coeff1, coeff_C_zero]; ring
  unfold lin
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun q hq => ?_, ?_⟩
    · have := h1 q hq; rw [hP q hq] at this
      have : ((MvPolynomial.eval n q : ℤ) : ℚ) = 0 := by linarith
      exact_mod_cast this
    · rw [hS] at h2
      have : (n 0 : ℚ) = (e : ℚ) := by linarith
      exact_mod_cast this
  · rintro ⟨h1, h2⟩
    refine ⟨fun q hq => by rw [hP q hq, h1 q hq]; simp, ?_⟩
    rw [hS, h2]; push_cast; ring

end
end QCF
