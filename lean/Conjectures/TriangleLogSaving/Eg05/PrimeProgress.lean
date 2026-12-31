import Conjectures.TriangleLogSaving.Eg05.Progress
import Main
import Conjectures.Goldbach.GrhProgressionError
import Mathlib.NumberTheory.Chebyshev

open Finset ArithmeticFunction
open scoped Classical BigOperators
noncomputable section
namespace EG05

def initial (q a X : ℕ) := ((range (X+1)).filter Nat.Prime).filter fun p => p % q = a % q
def vonM (q a X : ℕ) :=
  ∑ n ∈ (range (X+1)).filter (fun p => p % q = a % q), vonMangoldt n

lemma prime_remainder (q a X : ℕ) :
    |vonM q a X - ∑ p ∈ initial q a X, mass p| ≤
      Chebyshev.psi X - Chebyshev.theta X := by
  let S := (range (X+1)).filter fun p => p % q = a % q
  have hp : S.filter Nat.Prime = initial q a X := by
    ext p
    simp only [S,initial,mem_filter]; tauto
  have e : vonM q a X - ∑ p ∈ initial q a X, mass p =
      ∑ n ∈ S.filter (fun p => ¬p.Prime), vonMangoldt n := by
    rw [← hp,show (∑ p ∈ S.filter Nat.Prime, mass p) =
      ∑ p ∈ S.filter Nat.Prime, vonMangoldt p from
        sum_congr rfl (fun _ h => (vonMangoldt_apply_prime (mem_filter.mp h).2).symm)]
    exact sub_eq_iff_eq_add'.mpr (sum_filter_add_sum_filter_not S Nat.Prime vonMangoldt).symm
  rw [e,abs_of_nonneg (sum_nonneg fun _ _ => vonMangoldt_nonneg),
    Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
  have e' : (∑ n ∈ S.filter (fun p => ¬p.Prime), vonMangoldt n) =
      ∑ n ∈ (S.filter (fun p => ¬p.Prime)).erase 0, vonMangoldt n := by
    symm
    apply sum_subset (erase_subset _ _)
    intro n hn hne
    have he : n = 0 := by_contra fun h => hne (mem_erase.mpr ⟨h,hn⟩)
    rw [he,ArithmeticFunction.map_zero]
  rw [e']
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
  intro n hn
  obtain ⟨hn,hh⟩ := mem_erase.mp hn
  obtain ⟨hx,hp'⟩ := mem_filter.mp hh
  have := mem_range.mp (mem_filter.mp hx).1
  exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),hp'⟩

lemma class_initial {I : Segment} {M : ℕ} (h : Proper I M) (q a : ℕ) :
    ∑ p ∈ I.classSet q a, mass p =
      (∑ p ∈ initial q a I.hi, mass p) - ∑ p ∈ initial q a I.lo, mass p := by
  have hi : initial q a I.lo ⊆ initial q a I.hi :=
    filter_subset_filter _ (filter_subset_filter _ (range_mono (Nat.succ_le_succ h.order)))
  have he : I.classSet q a = initial q a I.hi \ initial q a I.lo := by
    ext p
    simp only [Segment.classSet,Segment.primes,Segment.base,initial,mem_filter,mem_range,
      Nat.lt_succ_iff,mem_Ioc,mem_sdiff]
    constructor
    · rintro ⟨⟨⟨hl,hh⟩,hp⟩,hr⟩
      exact ⟨⟨⟨hh,hp⟩,hr⟩,fun h' => hl.not_ge h'.1.1⟩
    · rintro ⟨⟨⟨hh,hp⟩,hr⟩,h'⟩
      exact ⟨⟨⟨lt_of_not_ge fun hl => h' ⟨⟨hl,hp⟩,hr⟩,hh⟩,hp⟩,hr⟩
  rw [he,sum_sdiff_eq_sub hi]

lemma initial_bound : ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → a.Coprime q → 2 ≤ X →
    |(∑ p ∈ initial q a X, mass p) - (X:ℝ)/q.totient| ≤
    C * Real.sqrt X * (1 + Real.log (2*q*X)^2) := by
  obtain ⟨K,hK,hg⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  obtain ⟨R,hr⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨K+|R|,by positivity,?_⟩
  intro q a X hq ha hx
  have ht := prime_remainder q a X
  rw [abs_sub_comm] at ht
  have h1 := ht.trans ((hr X).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
  have h2 : |vonM q a X - (X:ℝ)/q.totient| ≤
      K * Real.sqrt X * (Real.log (2*q*X))^2 := hg q a X hq ha hx
  apply (abs_sub_le _ (vonM q a X) _).trans ((add_le_add h1 h2).trans ?_)
  have h3 : 0 ≤ |R| * Real.sqrt X * Real.log (2*q*X)^2 := by positivity
  have h4 : 0 ≤ K * Real.sqrt X := by positivity
  linarith only [h3,h4]

theorem progress_source : ∃ C : ℝ, 0 < C ∧ ∀ P M : ℕ, 100 ≤ P → C ≤ P →
    M = P^100 → Real.log M ≤ P → Progress M P := by
  obtain ⟨C,hC,g⟩ := initial_bound
  refine ⟨C,hC,?_⟩
  intro P M hp hc he hl I hI q a hq hm ha
  have h1 : (100:ℝ) ≤ P := by exact_mod_cast hp
  have h2 : 1 ≤ (P:ℝ) := by linarith
  have h3 : 2 ≤ M := (hI.lower.trans hI.order).trans hI.upper
  have h4 : 0 < (M:ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h5 (X : ℕ) (hx : 2 ≤ X) (hh : X ≤ M) :
      |(∑ p ∈ initial q a X, mass p) - (X:ℝ)/q.totient| ≤ (P:ℝ)^59 := by
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
    have hx' : (2:ℝ) ≤ X := by exact_mod_cast hx
    have hx1 : 1 ≤ (2:ℝ)*q*X := by nlinarith
    have hx2 : (2:ℝ)*q*X ≤ (M:ℝ)^3 := by
      rw [pow_succ,sq]
      exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul h3 hm) hh
    have h6 : Real.log (2*q*X) ≤ 3*P := by
      apply (Real.log_le_log (by linarith) hx2).trans
      rw [Real.log_pow,Nat.cast_ofNat]; linarith
    have h7 : 1 + Real.log (2*q*X)^2 ≤ 10*(P:ℝ)^2 := by
      nlinarith only [pow_le_pow_left₀ (Real.log_nonneg hx1) h6 2,h2]
    have h8 : Real.sqrt X ≤ (P:ℝ)^50 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity,by rw [← pow_mul]; exact_mod_cast hh.trans_eq he⟩
    apply le_trans (g q a X hq ha hx)
    apply le_trans (mul_le_mul (mul_le_mul hc h8 (by positivity) (by positivity)) h7
      (by positivity) (by positivity))
    have h9 : (10:ℝ) ≤ P := by linarith
    convert (mul_le_mul_of_nonneg_right h9 (by positivity : 0 ≤ (P:ℝ)^53)).trans
      (le_trans (le_of_eq (by ring)) (pow_le_pow_right₀ h2 (by decide : 54 ≤ 59))) using 1 <;> ring
  rw [class_initial hI q a,I.base_card,Nat.cast_sub hI.order,sub_div,sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  have h6 := h5 _ (hI.lower.trans hI.order) hI.upper
  have h7 := h5 _ hI.lower (hI.order.trans hI.upper)
  apply (add_le_add h6 h7).trans
  rw [← two_mul,pow_succ' (P:ℝ) 59]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end EG05
end
