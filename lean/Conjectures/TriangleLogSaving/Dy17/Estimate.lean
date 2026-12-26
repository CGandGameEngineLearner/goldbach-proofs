import Mathlib
import Conjectures.TriangleLogSaving.Dy17.Weight

open Finset ArithmeticFunction Filter
open scoped BigOperators
noncomputable section
namespace DYSeparation

def large (X m : ℕ) := m.primeFactors.filter (fun p => X < p^2)

def probe (X m : ℕ) := ∑ p ∈ large X m, normL (lg X) p

def largeTerm (X d : ℕ) :=
  if d.Prime ∧ X < d^2 then (normL (lg X) d)^2 else 0

lemma square_probe {X m : ℕ} (hm : m ∈ box X) :
    (probe X m)^2 = ∑ d ∈ m.divisors, largeTerm X d := by
  have hs : large X m = m.divisors.filter (fun d => d.Prime ∧ X < d^2) := by
    ext d
    simp only [large,mem_filter,Nat.mem_primeFactors,Nat.mem_divisors]
    tauto
  have he : (∑ d ∈ m.divisors, largeTerm X d) =
      ∑ d ∈ large X m, (normL (lg X) d)^2 := by
    rw [hs,sum_filter]; rfl
  rw [he,probe]
  rcases (large X m).eq_empty_or_nonempty with h|⟨p,hp⟩
  · simp [h]
  have hh : large X m = {p} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨hp, fun q hq => ?_⟩
    by_contra hne
    obtain ⟨⟨hp',dp,_⟩,hp2⟩ := (show (p.Prime ∧ p ∣ m ∧ m ≠ 0) ∧ X < p^2 by
      simpa only [large,mem_filter,Nat.mem_primeFactors] using hp)
    obtain ⟨⟨hq',dq,_⟩,hq2⟩ := (show (q.Prime ∧ q ∣ m ∧ m ≠ 0) ∧ X < q^2 by
      simpa only [large,mem_filter,Nat.mem_primeFactors] using hq)
    have hd := ((Nat.coprime_primes hq' hp').mpr hne).mul_dvd_of_dvd_of_dvd dq dp
    have hx := (Nat.le_of_dvd (box_pos hm) hd).trans (box_le hm)
    rcases le_total p q with h1|h1
    · exact (not_lt.mpr ((show p^2 ≤ q*p by rw [sq]; gcongr).trans hx)) hp2
    · exact (not_lt.mpr ((show q^2 ≤ q*p by rw [sq]; gcongr).trans hx)) hq2
  simp [hh]

variable {X : ℕ} {θ : ℝ} {I : Finset ℕ} {h : ℕ → ℝ}

lemma same_avg (s : Tests X θ I h) (w : Window θ) :
    (∑ m ∈ I, h m * (probe X m)^2) =
      ∑ m ∈ I, h m * mainTerm (lg X) w.f m := by
  have he := s.cancel (fun d => largeTerm X d - primeWeight (lg X) w.f d) (by
    intro d hd hh
    have hx : X < d^2 := by
      by_contra! hle
      have ht := lg_mono (pow_pos hd 2) hle
      rw [lg_pow] at ht
      norm_num at ht
      have hlt := (lt_div_iff₀ s.pos).mp hh
      have hl := s.lt
      linarith [mul_lt_mul_of_pos_right hl s.pos, s.pos]
    unfold largeTerm primeWeight
    rw [w.top _ hh.le]
    by_cases hp : d.Prime
    · rw [ite_eq_left ⟨hp,hx⟩,ite_eq_left hp,sq,sub_self]
    · simp [hp])
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  refine (sum_congr rfl fun m hm => ?_).trans he
  rw [square_probe (s.sub hm), ← mul_sub, mainTerm, sum_sub_distrib]

def costCoeff {θ : ℝ} (w : Window θ) := 4*w.C*(4+2*sqMass) + 4*(1 + 65*w.C)

lemma central_estimate (s : Tests X θ I h) (w : Window θ) {u : ℝ}
    (hu : 1 ≤ u) (hL : lg X = u^3) :
    |∑ m ∈ I, h m * (probe X m)^2| ≤ costCoeff w / u * X := by
  rw [same_avg s w]
  refine (weighted_bound s w hu hL).trans ?_
  have hup : 0 < u := by linarith
  have huu : 1 ≤ u^2 := by nlinarith
  have h1 := w.reg.pos
  have hq := sqMass_nn
  have hp : 0 ≤ 4*w.C*(4+2*sqMass) + 4*(1+w.C) := by positivity
  have hth := mul_le_mul_of_nonneg_left huu hp
  rw [hL]
  unfold costCoeff
  field_simp
  linarith [mul_le_mul_of_nonneg_left hth (Nat.cast_nonneg (α := ℝ) X)]

lemma large_k {A : ℝ} (ha : 1 ≤ A) :
    ∃ K : ℕ, 12 ≤ K ∧ ∀ k : ℕ, K ≤ k →
    ∃ u : ℝ, A ≤ u ∧ lg (2^k) = u^3 := by
  have ht : 0 < lg 2 := Real.log_pos (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_ge (A^3 / lg 2)
  refine ⟨max N 12, le_max_right .., fun k hk => ?_⟩
  have h : A^3 ≤ lg (2^k) := by
    rw [lg_pow]
    exact (div_le_iff₀ ht).mp (hN.trans (Nat.cast_le.mpr ((le_max_left ..).trans hk)))
  let u := lg (2^k) ^ ((↑(3:ℕ) : ℝ)⁻¹)
  have he : u^3 = lg (2^k) :=
    Real.rpow_inv_natCast_pow (lg_nonneg _) (by decide)
  have hu : 0 ≤ u := Real.rpow_nonneg (lg_nonneg _) _
  exact ⟨u,(pow_le_pow_iff_left₀ (by linarith : 0 ≤ A) hu (by decide : 3 ≠ 0)).mp
    (h.trans_eq he.symm),he.symm⟩

end DYSeparation

