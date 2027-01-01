import Conjectures.LanglandsBridges.Assembly.BoundedLift
open Filter Polynomial
namespace DanusWeil.Places
variable {Γ K : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ)
def factor (t : K) := 1 + t*(t-1)
theorem small_pow (t : K) (ht : v (t-1) < 1) (m : ℕ) : v (t^m-1) < 1 := by
  have hu := v.map_eq_of_sub_lt (x := 1) (y := t) (by simpa using ht)
  rw [map_one] at hu
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,show t^n*t-1 = (t^n-1)*t + (t-1) by ring]
    apply v.map_add_lt _ ht
    rwa [map_mul,hu,mul_one]

theorem eventually_unit (x : K) (hx : v x ≤ 1) :
    ∀ᶠ n : ℕ in atTop, v (factor (x^(6^n))) = 1 := by
  by_cases h : ∃ n : ℕ, v (factor (x^(6^n))) < 1
  · obtain ⟨n,hn⟩ := h
    let t := x^(6^n)
    have ht : v t ≤ 1 := by unfold t;rw [map_pow];exact pow_le_one₀ zero_le hx
    have hl : v (t^6 - 1) < 1 := by
      rw [show t^6-1 = factor t * ((t+1)*(t^3-1)) by unfold factor;ring,map_mul]
      refine (mul_le_of_le_one_right' ?_).trans_lt hn
      rw [map_mul]
      exact mul_le_one' (v.map_add_le ht (map_one v).le)
        (v.map_sub_le (by rw [map_pow];exact pow_le_one₀ zero_le ht) (map_one v).le)
    filter_upwards [eventually_ge_atTop (n+1)] with m hm
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
    have hm' : v (x ^ (6 ^ (n+1+j)) - 1) < 1 := by
      rw [pow_add,pow_succ,pow_mul,pow_mul]
      exact small_pow v _ hl _
    apply v.map_one_add_of_lt
    rw [map_mul,map_pow]
    exact (mul_le_of_le_one_left' (pow_le_one₀ zero_le hx)).trans_lt hm'
  · push Not at h
    apply Eventually.of_forall
    intro n
    have ht : v (x^(6^n)) ≤ 1 := by rw [map_pow];exact pow_le_one₀ zero_le hx
    apply le_antisymm _ (h n)
    apply v.map_add_le (map_one v).le
    rw [map_mul]
    exact mul_le_one' ht (v.map_sub_le ht (map_one v).le)

theorem eventually_dominates (x : K) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ v (factor (x^(6^n))) ∧ v x ≤ v (factor (x^(6^n))) := by
  rcases le_or_gt (v x) 1 with hx|hx
  · filter_upwards [eventually_unit v x hx] with n hn
    rw [hn]
    exact ⟨le_rfl,hx⟩
  apply Eventually.of_forall
  intro n
  let t := x^(6^n)
  have h : v x ≤ v t := by unfold t;rw [map_pow];exact le_self_pow₀ hx.le (by positivity)
  have ht := hx.trans_le h
  have h1 : v (t-1) = v t := v.map_sub_eq_of_lt_left (by simpa using ht)
  have hh : v t ≤ v (t*(t-1)) := by rw [map_mul,h1];exact le_mul_of_one_le_right' ht.le
  change 1 ≤ v (1+t*(t-1)) ∧ v x ≤ v (1+t*(t-1))
  rw [v.map_add_eq_of_lt_right (by rw [map_one];exact ht.trans_le hh)]
  exact ⟨ht.le.trans hh,h.trans hh⟩
variable (F : Type) [Field F] (ν : Valuation (AlgebraicClosure F) Γ)
local notation "AutF" => Gal(AlgebraicClosure F/F)

theorem orbit_finite (x : AlgebraicClosure F) :
    (Set.range (fun g : AutF => g x)).Finite := by
  classical
  apply ((minpoly F x).aroots (AlgebraicClosure F)).toFinset.finite_toSet.subset
  rintro _ ⟨g,rfl⟩
  exact Multiset.mem_toFinset.mpr (mem_aroots.mpr
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x),minpoly.aeval_algHom F g.toAlgHom x⟩)

theorem clear_denominator (x : AlgebraicClosure F) (hx : ν x ≤ 1) :
    ∃ y : AlgebraicClosure F, ν y = 1 ∧ y ∈ bounded F ν ∧ x*y ∈ bounded F ν := by
  have hh : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.range (fun g : AutF => g x),
      1 ≤ ν (factor (t^(6^n))) ∧ ν t ≤ ν (factor (t^(6^n))) :=
    (eventually_all_finite (orbit_finite F x)).mpr fun t _ => eventually_dominates ν t
  obtain ⟨n,h1,h2⟩ := ((eventually_unit ν x hx).and hh).exists
  let z := factor (x^(6^n))
  have hz (g : AutF) : 1 ≤ ν (g z) ∧ ν (g x) ≤ ν (g z) := by
    simpa only [z,factor,map_add,map_sub,map_mul,map_one,map_pow] using h2 _ ⟨g,rfl⟩
  refine ⟨z⁻¹,?_,?_,?_⟩
  · rw [Valuation.map_inv,show ν z = 1 from h1,inv_one]
  · intro g
    rw [map_inv₀,Valuation.map_inv,inv_le_one₀ (zero_lt_one.trans_le (hz g).1)]
    exact (hz g).1
  · intro g
    rw [map_mul,map_inv₀,← div_eq_mul_inv,Valuation.map_div,div_le_one₀ (zero_lt_one.trans_le (hz g).1)]
    exact (hz g).2
#print axioms clear_denominator
end DanusWeil.Places
