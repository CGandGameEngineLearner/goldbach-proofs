import Conjectures.Goldbach.SurplusAffineHingeMove.HEuler
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Intervals

/- A uniform comparison of the odd factors with the totient. The same finite
   telescoping argument used in AlpogeAquilaHingeSmallFactorBoundedRank.Primes
   also deals directly with the product over all natural numbers. -/
namespace NianAffineMove
noncomputable section
open Finset Filter
def baseFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1

def series (N : ℕ) := 2 * (∏' p : ℕ, baseFactor p) * oddEuler N

private lemma telescopic (m : ℕ) :
    ∏ p ∈ Icc 3 (m+2), (1-1/((p:ℝ)-1)^2) =
       ((m:ℝ)+2) / (2*((m:ℝ)+1)) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show m+1+2 = m+2+1 by omega,prod_Icc_succ_top (by omega : 3 ≤ m+2+1),ih]
    push_cast
    rw [show (m:ℝ)+2+1-1=(m:ℝ)+2 by ring]
    field_simp
    ring

lemma baseFinite (s : Finset ℕ) : 1/2 ≤ ∏ p ∈ s, baseFactor p := by
  let R := s.filter (fun p => p.Prime ∧ 2 < p)
  let m := s.sup id
  have hsub : R ⊆ Icc 3 (m+2) := by
    intro p hp
    have hv : p ≤ m := le_sup (f:=id) (mem_filter.mp hp).1
    have hh := (mem_filter.mp hp).2.2
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have h0 : 1/2 ≤ ((m:ℝ)+2) / (2*((m:ℝ)+1)) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  rw [←telescopic] at h0
  unfold baseFactor
  rw [← prod_filter]
  refine h0.trans (prod_le_prod_of_subset_of_le_one₀ hsub ?_ ?_)
  · intro i hi
    have hi' : (3:ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
    have hi'' : 1 ≤ ((i:ℝ)-1)^2 := by nlinarith
    exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ)<((i:ℝ)-1)^2)).mpr hi'')
  · intro i _ _
    exact sub_le_self _ (by positivity)

lemma series_floor (N : ℕ) : oddEuler N ≤ series N := by
  have hf : 1/2 ≤ ∏' p : ℕ, baseFactor p := by
    by_cases h : Multipliable baseFactor
    · exact ge_of_tendsto h.hasProd (Eventually.of_forall baseFinite)
    · rw [tprod_eq_one_of_not_multipliable h]
      norm_num
  exact le_mul_of_one_le_left (oddEuler_pos N).le (by linarith)

lemma series_pos (N : ℕ) : 0 < series N := (oddEuler_pos N).trans_le (series_floor N)

lemma oddEuler_totient (g : ℕ) : (g.totient:ℝ)*oddEuler g ≤ 2*g := by
  have ht : (g.totient:ℝ) = g * ∏ p ∈ g.primeFactors, (1-(p:ℝ)⁻¹) := by
    have hx := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors g)
    push_cast at hx
    exact hx
  have hterm (p : ℕ) (hp : p ∈ g.primeFactors) :
      let t : ℝ := (1-(p:ℝ)⁻¹)*(if 2 < p then ((p:ℝ)-1)/((p:ℝ)-2) else 1)*baseFactor p
      0 ≤ t ∧ t ≤ 1 := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    by_cases h : 2 < p
    · have hu : (2:ℝ) < p := by exact_mod_cast h
      have hp0 : 0 < (p:ℝ) := by linarith
      have h1 : 0 < (p:ℝ)-1 := by linarith
      have h2 : 0 < (p:ℝ)-2 := by linarith
      simp only [baseFactor, ite_eq_left h, ite_eq_left (And.intro hpr h)]
      rw [show (1-(p:ℝ)⁻¹)*(((p:ℝ)-1)/((p:ℝ)-2))*(1-1/((p:ℝ)-1)^2) = 1 by
        field_simp
        ring]
      norm_num
    · have hp2 : p = 2 := by have := hpr.two_le; omega
      subst p
      norm_num [baseFactor]
  have hprod : (g.totient:ℝ)*oddEuler g* (∏ p ∈ g.primeFactors, baseFactor p) ≤ g := by
    unfold oddEuler
    rw [ht,prod_filter,mul_assoc,mul_assoc,← prod_mul_distrib,← prod_mul_distrib]
    apply mul_le_of_le_one_right (Nat.cast_nonneg _)
    simp_rw [←mul_assoc]
    exact prod_le_one₀ (fun p hp => (hterm p hp).1) (fun p hp => (hterm p hp).2)
  have hq := mul_le_mul_of_nonneg_left (baseFinite g.primeFactors)
    (mul_nonneg (Nat.cast_nonneg g.totient) (oddEuler_pos g).le)
  linarith only [hq,hprod]

end
end NianAffineMove
