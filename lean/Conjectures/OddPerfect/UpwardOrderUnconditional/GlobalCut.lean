import Conjectures.OddPerfect.UpwardOrderUnconditional.EulerCompletion
import Conjectures.OddPerfect.UpwardOrderUnconditional.OrderBalance

/-!
Tests on arbitrary coprime pieces of a perfect number, and on any set of
prime-power rows, including rows with arbitrarily large exponents.
-/
namespace LocalBalance
open Finset

theorem sigma_mul {a b : ℕ} (hc : a.Coprime b) :
    sigma (a*b) = sigma a * sigma b := by
  have hs (n : ℕ) : sigma n = ArithmeticFunction.sigma 1 n :=
    (ArithmeticFunction.sigma_one_apply n).symm
  rw [hs, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc, ← hs, ← hs]

theorem divisor_budget {n d : ℕ} (hn : n.Perfect) (hd : d ∣ n) :
    sigma d ≤ 2*d := by
  obtain ⟨k,rfl⟩ := hd
  have hp := hn.2
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hp
  have hsub : d.divisors.image (fun x => x*k) ⊆ (d*k).divisors := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.mem_divisors.mp hx).1 (dvd_refl k),hp.ne'⟩
  have hle := sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
  rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hk h), ← sum_mul,
    (Nat.perfect_iff_sum_divisors_eq_two_mul hp).mp hn, ← mul_assoc] at hle
  exact Nat.le_of_mul_le_mul_right hle hk

def num (m : ℕ) := sigma m / Nat.gcd (sigma m) m
def den (m : ℕ) := m / Nat.gcd (sigma m) m

/-- A normalized cut. For any coprime split m*x with odd sigma(m),
the unknown x must contain the reduced numerator. Its divisor sum can
be bounded using the reduced denominator alone. -/
theorem cut {m x : ℕ} (hn : (m*x).Perfect) (hcop : m.Coprime x) (ho : Odd (sigma m)) :
    num m ∣ x ∧ m.Coprime (num m) ∧ sigma (num m) ≤ 2 * den m := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by have := hn.2; simp [h] at this
  have hs : 0 < sigma m := by have := Nat.odd_iff.mp ho; omega
  let g := Nat.gcd (sigma m) m
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hm
  have he : sigma m = g * num m := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hm' : m = g * den m := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hsm : sigma m ∣ m*x := by
    apply (Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left
    have hv : sigma (m*x) = 2*(m*x) := (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
    rw [← hv,sigma_mul hcop]
    exact dvd_mul_right _ _
  have hd : num m ∣ x := by
    have hv : num m ∣ den m * x := by
      apply (Nat.mul_dvd_mul_iff_left hg).mp
      rw [← mul_assoc,← hm',← he]
      exact hsm
    exact (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left hv
  have hc := hcop.coprime_dvd_right hd
  have hbud := divisor_budget hn (Nat.mul_dvd_mul_left m hd)
  rw [sigma_mul hc] at hbud
  have hs' : 0 < g * num m := he ▸ hs
  refine ⟨hd,hc,Nat.le_of_mul_le_mul_left ?_ hs'⟩
  calc
    _ = sigma m * sigma (num m) := by rw [← he]
    _ ≤ 2*(m*num m) := hbud
    _ = 2*((g*den m)*num m) := congrArg (fun z => 2*(z*num m)) hm'
    _ = _ := by ring

/-- If a set of short geometric sums is forced, any odd divisor of
their product must itself have abundancy at most two. -/
theorem row_cut {n F : ℕ} (hn : n.Perfect) (hF : Odd F) (s : Finset ℕ) (d : ℕ → ℕ)
    (hs : ∀ p ∈ s, p ∈ n.primeFactors ∧ d p ∣ n.factorization p + 1)
    (hf : F ∣ ∏ p ∈ s, ∑ i ∈ range (d p), p^i) : sigma F ≤ 2*F := by
  apply divisor_budget hn
  apply (Nat.coprime_two_right.mpr hF).dvd_of_dvd_mul_left
  rw [← UpwardOrder.perfect_rows hn]
  refine hf.trans (dvd_trans ?_ (prod_dvd_prod_of_subset s n.primeFactors
    (UpwardOrder.row n) (fun p hp => (hs p hp).1)))
  refine prod_dvd_prod_of_dvd _ _ fun p hp => ?_
  obtain ⟨hm,hd⟩ := hs p hp
  have h1 := (Nat.prime_of_mem_primeFactors hm).one_lt
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.sub_pos_of_lt h1)
  rw [UpwardOrder.row, geom_sum_mul_of_one_le h1.le, geom_sum_mul_of_one_le h1.le]
  exact Nat.pow_sub_one_dvd_pow_sub_one p hd

end LocalBalance

#print axioms LocalBalance.cut
#print axioms LocalBalance.row_cut
