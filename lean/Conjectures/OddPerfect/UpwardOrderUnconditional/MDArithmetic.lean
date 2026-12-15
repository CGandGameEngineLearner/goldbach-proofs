import Conjectures.OddPerfect.UpwardOrderUnconditional.OrderBalance
import Conjectures.OddPerfect.UpwardOrderUnconditional.MDScale

/-! The cyclotomic label on each ordinary edge, including order one.
All arithmetic in this module is unconditional. -/
namespace UpwardOrder.MD
open Finset Polynomial
open scoped Classical
noncomputable section

def idx (x y : ℕ) := if deg x y = 1 then y else deg x y
def phiVal (d x : ℕ) := ((cyclotomic d ℤ).eval (x : ℤ)).natAbs
def cubic (x : ℕ) := x^2 + x + 1

theorem phi_three (x : ℕ) : phiVal 3 x = cubic x := by
  simp only [phiVal, cyclotomic_three, eval_add, eval_pow, eval_X, eval_one]
  change _ = x ^ 2 + x + 1
  exact congrArg Int.natAbs (show (x : ℤ)^2 + x + 1 = ((x^2+x+1 : ℕ) : ℤ) by simp)

theorem totient_four {d : ℕ} (hd : 5 ≤ d) (ho : Odd d) : 4 ≤ d.totient := by
  have hc : d.Coprime 2 := (Nat.coprime_two_left.mpr ho).symm
  have ha : d.Coprime (d - 1) :=
    (Nat.coprime_self_sub_left (show 1 ≤ d by omega)).mpr (Nat.coprime_one_left d) |>.symm
  have ht : (3 : ℕ) ≤ d.totient := by
    rw [Nat.totient_eq_card_coprime]
    have sub : {1, 2, d-1} ⊆ (range d).filter (fun i => d.Coprime i) := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rw [mem_filter, mem_range]
      rcases hi with rfl | rfl | rfl
      · exact ⟨by omega, Nat.coprime_one_right _⟩
      · exact ⟨by omega, hc⟩
      · exact ⟨by omega, ha⟩
    have hh := card_le_card sub
    rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
      card_singleton] at hh
    exact hh
  have he := Nat.totient_even (show 2 < d by omega)
  rw [Nat.even_iff] at he
  omega

theorem phi_big {d x : ℕ} (hd : 5 ≤ d) (ho : Odd d) (hx : 16 ≤ x) :
    x ^ 3 < phiVal d x := by
  have h1 := sub_one_pow_totient_lt_natAbs_cyclotomic_eval
    (n := d) (q := x) (by omega) (by omega)
  have h2 : (x-1)^4 ≤ (x-1)^d.totient :=
    Nat.pow_le_pow_right (by omega) (totient_four hd ho)
  have h3 : x^3 ≤ (x-1)^4 := by
    have h : x ^ 4 ≤ (2 * (x-1))^4 := Nat.pow_le_pow_left (by omega) _
    rw [mul_pow, pow_succ x] at h
    have k := Nat.mul_le_mul_left (x^3) hx
    norm_num at h
    omega
  exact lt_of_le_of_lt (h3.trans h2) h1

theorem phi_sq {d x : ℕ} (hd : 1 < d) (ho : Odd d) (hx : 16 ≤ x) :
    x ^ 2 < phiVal d x := by
  by_cases d3 : d = 3
  · rw [d3,phi_three,cubic]
    omega
  rw [Nat.odd_iff] at ho
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))
    (phi_big (by omega) (Nat.odd_iff.mpr ho) hx)

theorem ordered_edge {n x y : ℕ} (hin : x ∈ incoming n y) (hy : y.Prime)
    (he : Even (n.factorization x)) :
    1 < idx x y ∧ Odd (idx x y) ∧ idx x y ∣ n.factorization x + 1 ∧
    y ∣ phiVal (idx x y) x ∧ phiVal (idx x y) x ∣ row n x := by
  let : Fact y.Prime := ⟨hy⟩
  obtain ⟨hxm, _, hr⟩ := mem_filter.mp hin
  have hx := Nat.prime_of_mem_primeFactors hxm
  rw [Nat.sum_divisors_prime_pow hx] at hr
  simp only [id_eq] at hr
  have cp : (x : ZMod y)^(n.factorization x + 1) = 1 := by
    have dv : y ∣ x^(n.factorization x + 1) - 1 := by
      rw [← geom_sum_mul_of_one_le hx.one_lt.le]
      exact dvd_mul_of_dvd_left hr _
    rwa [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hx.pos),
      Nat.cast_pow, Nat.cast_one, sub_eq_zero] at dv
  have dg : deg x y ∣ n.factorization x + 1 := orderOf_dvd_of_pow_eq_one cp
  have caseone (h : deg x y = 1) : (x : ZMod y) = 1 := orderOf_eq_one_iff.mp h
  have hidx : 1 < idx x y ∧ idx x y ∣ n.factorization x + 1 := by
    unfold idx
    split
    next hi =>
      refine ⟨hy.one_lt, ?_⟩
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum] at hr
      simp only [Nat.cast_pow, caseone hi, one_pow, sum_const, card_range, nsmul_eq_mul,
        mul_one] at hr
      exact (ZMod.natCast_eq_zero_iff _ _).mp hr
    next hi =>
      have := Nat.pos_of_dvd_of_pos dg (by omega)
      exact ⟨by omega, dg⟩
  have oddlen : Odd (n.factorization x + 1) := by
    rw [Nat.even_iff] at he
    rw [Nat.odd_iff]
    omega
  refine ⟨hidx.1,oddlen.of_dvd_nat hidx.2,hidx.2,?_,?_⟩
  · have rt : (cyclotomic (idx x y) (ZMod y)).eval (x : ZMod y) = 0 := by
      unfold idx
      split
      next hi => simp [cyclotomic_prime, eval_finsetSum, caseone hi]
      next hi =>
        exact IsPrimitiveRoot.isRoot_cyclotomic (Nat.pos_of_dvd_of_pos dg (by omega))
          (IsPrimitiveRoot.orderOf (x : ZMod y))
    have cast := cyclotomic.eval_apply (x : ℤ) (idx x y) (Int.castRingHom (ZMod y))
    simp only [map_natCast, Int.coe_castRingHom] at cast
    rw [cast, ZMod.intCast_zmod_eq_zero_iff_dvd] at rt
    exact Int.natAbs_dvd_natAbs.mpr rt
  · have dv := (map_dvd (evalRingHom (x : ℤ))
      (cyclotomic_dvd_geom_sum_of_dvd ℤ hidx.2 (by omega)))
    simp only [coe_evalRingHom, eval_finsetSum, eval_pow, eval_X] at dv
    have eq : (∑ i ∈ range (n.factorization x + 1), (x : ℤ)^i) = (row n x : ℤ) := by
      simp [row]
    rw [eq] at dv
    exact Int.natAbs_dvd_natAbs.mpr dv

end
end UpwardOrder.MD
#print axioms UpwardOrder.MD.phi_sq
#print axioms UpwardOrder.MD.ordered_edge
