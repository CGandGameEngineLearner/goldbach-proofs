-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.Steps

open NumberField Filter Complex CongruenceSubgroup MeasureTheory Topology Asymptotics
open UpperHalfPlane hiding I
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm Manifold

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
namespace NewformCompleteLFunction
variable {a u v : ℕ → ℂ} (h1 : a 1 = 1) (hr : ∀ p m : ℕ, p.Prime → m ≠ 0 → a (p * m) = u p * a m - if p ∣ m then v p * a (m / p) else 0)

include hr in
lemma coeff_primePow_recurrence {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (j : ℕ) : a (p ^ (j + 2) * m) = u p * a (p ^ (j + 1) * m) - v p * a (p ^ j * m) := by
  have := hr p (p * (p ^ j * m)) hp (by have := hp.ne_zero; positivity)
  rw [ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.pos] at this
  rwa [pow_succ', mul_assoc, pow_succ', mul_assoc]
include h1 hr
lemma pow_mul' {p m : ℕ} (hp : p.Prime) (hm : ¬p ∣ m) (j : ℕ) : a (p ^ j * m) = a (p ^ j) * a m := by
  have m0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  induction j using Nat.twoStepInduction with
  | zero => simp [h1]
  | one =>
    have := hr p 1 hp one_ne_zero
    rw [mul_one, ite_eq_right hp.not_dvd_one] at this
    rw [pow_one, hr p m hp m0, ite_eq_right hm, this, h1]; ring
  | more j x y =>
    have := coeff_primePow_recurrence hr hp one_ne_zero j
    simp only [mul_one] at this
    rw [coeff_primePow_recurrence hr hp m0, x, y, this]; ring
lemma mul {m n : ℕ} (h : m.Coprime n) : a (m * n) = a m * a n := by
  induction m using Nat.recOnPrimePow with
  | zero => obtain rfl : n = 1 := by simpa using h
            simp [h1]
  | one => simp [h1]
  | prime_pow_mul m p j hp hm hj ih =>
    have hn : ¬p ∣ n := hp.coprime_iff_not_dvd.1 (h.coprime_dvd_left ((dvd_pow_self p hj.ne').mul_right m))
    rw [mul_assoc, pow_mul' h1 hr hp (hp.not_dvd_mul hm hn), ih h.coprime_mul_left, pow_mul' h1 hr hp hm, mul_assoc]
lemma euler {s : ℂ} (hs : LSeriesSummable a s) :
    HasProd (fun p : Nat.Primes => (1 - u p * ((p : ℕ) : ℂ) ^ (-s) + v p * (((p : ℕ) : ℂ) ^ (-s)) ^ 2)⁻¹) (LSeries a s) := by
  convert EulerProduct.eulerProduct_hasProd (f := LSeries.term a s) (by simp [h1]) (fun {m n} h => ?_) hs.norm (by simp) using 2 with p
  · have S : Summable fun j => LSeries.term a s (p ^ j) := hs.comp_injective (Nat.pow_right_injective p.2.two_le)
    have t (j : ℕ) : LSeries.term a s (p ^ j) = a (p ^ j) * (((p : ℕ) : ℂ) ^ (-s)) ^ j := by
      rw [LSeries.term_of_ne_zero (pow_ne_zero _ p.2.ne_zero), div_eq_mul_inv, ← cpow_neg, Nat.cast_pow, ← natCast_cpow_natCast_mul, cpow_nat_mul]
    simp only [t] at S ⊢
    generalize ((p : ℕ) : ℂ) ^ (-s) = X at S ⊢
    have s0 := S.hasSum
    have s1 := (hasSum_nat_add_iff' 1).2 s0
    have s2 := (hasSum_nat_add_iff' 2).2 s0
    have r := hr p 1 p.2 one_ne_zero
    rw [mul_one, ite_eq_right p.2.not_dvd_one, h1] at r
    have := s2.unique (((s1.mul_left (u p * X)).sub (s0.mul_left (v p * X ^ 2))).congr_fun fun j => by
      have := coeff_primePow_recurrence hr p.2 one_ne_zero j
      simp only [mul_one] at this
      rw [this]; ring)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, h1, r] at this
    exact inv_eq_of_mul_eq_one_right (by linear_combination this)
  · rfl
  · rcases eq_or_ne m 0 with rfl | m0
    · simp
    rcases eq_or_ne n 0 with rfl | n0
    · simp
    rw [LSeries.term_of_ne_zero m0, LSeries.term_of_ne_zero n0, LSeries.term_of_ne_zero (mul_ne_zero m0 n0), mul h1 hr h, Nat.cast_mul,
      natCast_mul_natCast_cpow, mul_div_mul_comm]
omit h1 hr

open Polynomial in
lemma quad (u v : ℂ) : ∃ x y : ℂ, u = x + y ∧ v = x * y ∧ (X ^ 2 - C u * X + C v).roots = {x, y} := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (u ^ 2 - 4 * v) two_pos
  obtain ⟨x, y, rfl, rfl⟩ : ∃ x y : ℂ, u = x + y ∧ v = x * y := ⟨(u + d) / 2, (u - d) / 2, by ring, by linear_combination hd / 4⟩
  refine ⟨x, y, rfl, rfl, ?_⟩
  rw [show X ^ 2 - C (x + y) * X + C (x * y) = (X - C x) * (X - C y) by simp only [map_add, map_mul]; ring,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero x) (X_sub_C_ne_zero y))]
  simp

variable {N : ℕ} (χ : DirichletCharacter ℂ N) (b : ℕ → ℂ) (p : ℕ)
lemma roots_prod (X : ℂ) : ((roots χ b p).map fun z => 1 - z * X).prod = 1 - b p * X + χ p * X ^ 2 := by
  obtain ⟨x, y, h, h', e⟩ := quad (b p) (χ p)
  rw [roots, e, h, h']
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy, Multiset.filter_singleton]
  ring
lemma roots_mem : (roots χ b p).card ≤ 2 ∧ ∀ z ∈ roots χ b p, z ≠ 0 ∧ z ^ 2 - b p * z + χ p = 0 := by
  obtain ⟨x, y, h, h', e⟩ := quad (b p) (χ p)
  rw [roots, e, h, h']
  refine ⟨Multiset.card_le_card (Multiset.filter_le _ _), fun z hz => ?_⟩
  simp only [Multiset.mem_filter, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
  obtain ⟨rfl | rfl, z0⟩ := hz <;> exact ⟨z0, by ring⟩

lemma mellin_conj (F : ℝ → ℂ) (s : ℂ) : mellin (fun y => conj (F y)) s = conj (mellin F (conj s)) := by
  rw [mellin, mellin, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
  have := cpow_conj (y : ℂ) (s - 1) (by rw [arg_ofReal_of_nonneg hy.le]; exact Real.pi_ne_zero.symm)
  simp only [map_sub, map_one, conj_ofReal] at this
  simp [this]

lemma invGammaFactor_eq_prod_inv (μ : Multiset ℂ) (s : ℂ) : SelbergMembership.ig μ s = (μ.map fun m => Gammaℝ (s + m)).prod⁻¹ := Multiset.prod_map_inv
end NewformCompleteLFunction
end GeneralLinearForms.ClassicalNewforms
