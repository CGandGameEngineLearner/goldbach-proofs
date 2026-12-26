import Conjectures.CenterManuscripts.PlaneMazurBound.Field29

/-!
Bounding the different of the sextic field. Over the cubic subfield
we use the integral generator v, with relative polynomial
X² − X + θ² + θ − 1. Its derivative has absolute norm 29.
-/

noncomputable section
namespace X29
namespace Diff

open NumberField Module Polynomial IntermediateField
open scoped nonZeroDivisors

def v : 𝓞 K := 7*α + (ω*(4-2*θ+θ^2)-5+θ-4*θ^2)

theorem relation : v^2-v+(θ^2+θ-1)=0 := by
  apply mul_left_cancel₀ (show (29:𝓞 K) ≠ 0 by norm_num)
  unfold v
  linear_combination 49*expr_sq + (14*(ω*(4-2*θ+θ^2)-5+θ-4*θ^2)-7)*expr +
    (-41*θ^4+136*θ^3-366*θ^2+404*θ-376)*quad +
    ((245*ω-775)*θ - 637*ω+1957)*cubic

theorem relative_norm :
    Algebra.norm ℤ (2*v-1) = 29 ∨ Algebra.norm ℤ (2*v-1) = -29 := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  have he : (2*v-1)^2 = 5-4*θ-4*θ^2 := by linear_combination 4*relation
  rw [← map_pow,he]
  have hn := norm_by_three (5-4*θ-4*θ^2) (-15) 107 (-29)
    (by
      push_cast
      linear_combination (-64*θ^3-128*θ^2-64*θ+128)*cubic)
    (by decide +kernel)
  exact hn.trans (by norm_num)

theorem base_norm : Algebra.norm ℤ (3*θ^2+2*θ) = 116^2 := by
  have hn := norm_by_three (3*θ^2+2*θ) (-1) 0 (-116)
    (by
      push_cast
      linear_combination (27*θ^3+27*θ^2-58)*cubic)
    (by decide +kernel)
  exact hn.trans (by norm_num)

theorem adjoin_v : Algebra.adjoin L {algebraMap (𝓞 K) K v} = ⊤ := by
  have hp : Nat.Prime (finrank L K) := by rw [degree_KL]; decide
  refine ((Subalgebra.isSimpleOrder_of_finrank_prime L K hp).eq_bot_or_eq_top
    (Algebra.adjoin L {algebraMap (𝓞 K) K v})).resolve_left ?_
  intro h
  have hm : algebraMap (𝓞 K) K v ∈ (⊥ : Subalgebra L K) :=
    h ▸ Algebra.subset_adjoin (Set.mem_singleton _)
  obtain ⟨a,ha⟩ := Algebra.mem_bot.mp hm
  have he : algebraMap (𝓞 K) K (2*v-1) = algebraMap L K (2*a-1) := by
    rw [map_sub,map_mul,map_one,map_ofNat,map_sub,map_mul,map_one,map_ofNat,ha]
  have hn : (Algebra.norm ℤ (2*v-1):ℚ) = (Algebra.norm ℚ (2*a-1))^2 := by
    change algebraMap ℤ ℚ (Algebra.norm ℤ (2*v-1)) = _
    rw [← Algebra.norm_localization (Sₘ:=K) ℤ (nonZeroDivisors ℤ),he,
      ← Algebra.norm_norm (S:=L),Algebra.norm_algebraMap,degree_KL,map_pow]
  have hs : IsSquare (Algebra.norm ℤ (2*v-1):ℚ) :=
    ⟨_,hn.trans (sq _)⟩
  rcases relative_norm with h|h <;> rw [h] at hs
  · exact (by decide +kernel : ¬ IsSquare (((29:ℤ):ℚ))) hs
  · exact (by decide +kernel : ¬ IsSquare (((-29:ℤ):ℚ))) hs

def thetaL : 𝓞 L := by
  refine ⟨AdjoinSimple.gen ℚ (θ:K),?_⟩
  apply (isIntegral_algebraMap_iff (B:=K)).mp
  exact θ.property

theorem map_thetaL : algebraMap (𝓞 L) (𝓞 K) thetaL = θ := rfl

theorem adjoin_thetaL : Algebra.adjoin ℚ {algebraMap (𝓞 L) L thetaL} = ⊤ := by
  have h := IsIntegral.of_finite ℚ (θ:K)
  change Algebra.adjoin ℚ {AdjoinSimple.gen ℚ (θ:K)} = ⊤
  rw [← adjoin.powerBasis_gen h]
  exact (adjoin.powerBasis h).adjoin_gen_eq_top

theorem diff_base : 3*thetaL^2+2*thetaL ∈ differentIdeal ℤ (𝓞 L) := by
  let f : ℤ[X] := X^3+X^2+2
  have he : aeval thetaL f = 0 := by
    apply NumberField.RingOfIntegers.algebraMap.injective L K
    simp only [f,map_add,map_pow,map_ofNat,aeval_X,map_zero,map_thetaL,cubic]
  have hD := aeval_derivative_mem_differentIdeal ℤ ℚ L thetaL adjoin_thetaL
  have hm : aeval thetaL (derivative f) ∈ differentIdeal ℤ (𝓞 L) := by
    obtain ⟨g,hg⟩ := minpoly.isIntegrallyClosed_dvd (IsIntegral.of_finite ℤ thetaL) he
    rw [hg,derivative_mul,map_add,map_mul,map_mul,minpoly.aeval,zero_mul,add_zero]
    exact Ideal.mul_mem_right _ _ hD
  simpa [f,derivative_pow,map_ofNat] using hm

theorem diff_relative : 2*v-1 ∈ differentIdeal (𝓞 L) (𝓞 K) := by
  let f : (𝓞 L)[X] := X^2-X+C (thetaL^2+thetaL-1)
  have he : aeval v f = 0 := by
    simp only [f,map_add,map_sub,map_pow,map_one,aeval_X,aeval_C,map_thetaL,relation]
  have hD := aeval_derivative_mem_differentIdeal (𝓞 L) L K v adjoin_v
  have hm : aeval v (derivative f) ∈ differentIdeal (𝓞 L) (𝓞 K) := by
    obtain ⟨g,hg⟩ := minpoly.isIntegrallyClosed_dvd (IsIntegral.of_finite (𝓞 L) v) he
    rw [hg,derivative_mul,map_add,map_mul,map_mul,minpoly.aeval,zero_mul,add_zero]
    exact Ideal.mul_mem_right _ _ hD
  simpa [f,derivative_pow,map_ofNat] using hm

theorem discr_bound : (NumberField.discr K).natAbs ≤ 390224 := by
  have hm : (2*v-1)*(3*θ^2+2*θ) ∈ differentIdeal ℤ (𝓞 K) := by
    rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 L) (𝓞 K)]
    apply Ideal.mul_mem_mul diff_relative
    simpa only [map_add,map_mul,map_pow,map_ofNat,map_thetaL] using
      Ideal.mem_map_of_mem (algebraMap (𝓞 L) (𝓞 K)) diff_base
  have hd := Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem (differentIdeal ℤ (𝓞 K))).mpr hm)
  rw [Ideal.absNorm_span_singleton, NumberField.absNorm_differentIdeal K,
    map_mul,base_norm] at hd
  have hf : (NumberField.discr K).natAbs ∣ 390224 := by
    rcases relative_norm with h|h <;> norm_num [h] at hd <;> exact hd
  exact Nat.le_of_dvd (by decide) hf

end Diff
end X29
end

noncomputable section
namespace X29

open NumberField Module Polynomial NumberField.InfinitePlace
open scoped nonZeroDivisors Real

namespace Minkowski

/-- Both primes over seven whose norm is seven have explicit generators. -/
def δ : 𝓞 K := 1+θ^2-α

theorem alpha_delta : α*δ = -2*θ^2+2*θ-3 := by
  unfold δ
  apply mul_left_cancel₀ (show (29:𝓞 K) ≠ 0 by norm_num)
  linear_combination (1+θ^2)*expr - expr_sq + ((-5*ω+17)*θ+13*ω-21)*cubic

theorem prime_alpha : Prime α := by
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Nat.irreducible_iff_prime,Ideal.absNorm_span_singleton,norm_alpha]
  decide

theorem prime_delta : Prime δ := by
  have hn := norm_by_three (-2*θ^2+2*θ-3) 13 11 7
    (by
      push_cast
      linear_combination (-8*θ^3+32*θ^2-40*θ+32)*cubic)
    (by decide +kernel)
  rw [← alpha_delta,map_mul,norm_alpha] at hn
  have he : Algebra.norm ℤ δ = -7 := by linarith only [hn]
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Nat.irreducible_iff_prime,Ideal.absNorm_span_singleton,he]
  decide

private theorem via_prime (P : Ideal (𝓞 K)) (hp : P.IsPrime)
    {x : 𝓞 K} (hx : x ∈ P) (hx' : Prime x) : Submodule.IsPrincipal P := by
  have hm := ((Ideal.span_singleton_prime hx'.ne_zero).mpr hx').isMaximal
    (by simp [hx'.ne_zero])
  rw [← hm.eq_of_le hp.ne_top ((Ideal.span_singleton_le_iff_mem P).mpr hx)]
  exact ⟨x,rfl⟩

theorem bound :
    (4 / π) ^ nrComplexPlaces K *
      ((Nat.factorial (finrank ℚ K):ℝ) / (finrank ℚ K:ℝ) ^ (finrank ℚ K) *
        Real.sqrt |(NumberField.discr K : ℝ)|) < 16 := by
  have hd : |(NumberField.discr K : ℝ)| ≤ 390224 := by
    have h : ((NumberField.discr K).natAbs:ℝ) ≤ 390224 := by exact_mod_cast Diff.discr_bound
    simpa using h
  have hroot : Real.sqrt |(NumberField.discr K : ℝ)| ≤ 625 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hd]⟩
  rw [complex_places,degree]
  calc
    _ ≤ (4 / (3.14:ℝ))^2 * ((Nat.factorial 6:ℝ) / ((6:ℕ):ℝ)^6 * 625) := by
      have hπ : (4:ℝ) / π ≤ 4 / 3.14 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_d2.le
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hπ 2)
        (mul_le_mul_of_nonneg_left hroot (by positivity)) (by positivity) (by positivity)
    _ < _ := by norm_num [Nat.factorial]

/-- The residue-field sizes forced by the Minkowski bound leave
only the rational primes 2 and 7. -/
private theorem small_primes {p n N : ℕ} (hp : p.Prime) (hn : 0 < n)
    (he : N = p^n) (hN : N < 16) :
    p=2 ∨ (p=3 ∧ (N=3 ∨ N=9)) ∨
      ((p=5 ∨ p=7 ∨ p=11 ∨ p=13) ∧ N=p) := by
  by_cases h : p=2
  · exact Or.inl h
  right
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  have hpn : p ≤ N := by rw [he]; exact Nat.le_self_pow hn.ne' p
  have hn3 : n < 3 := by
    by_contra! h
    have hh := le_trans (Nat.pow_le_pow_left h3 3) (Nat.pow_le_pow_right hp.pos h)
    omega
  have hlist : p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 := by
    have hp16 : p < 16 := by omega
    interval_cases p <;> first | decide | norm_num at hp
  rcases hlist with rfl|hlist
  · left
    refine ⟨rfl,?_⟩
    interval_cases n <;> norm_num at he <;> omega
  right
  refine ⟨hlist,?_⟩
  have h5 : 5 ≤ p := by omega
  have hn1 : n = 1 := by
    by_contra h
    have h2 : 2 ≤ n := by omega
    have hh := le_trans (Nat.pow_le_pow_left h5 2) (Nat.pow_le_pow_right hp.pos h2)
    omega
  rw [he,hn1,pow_one]

private theorem classify {R : Type*} [Field R] (x : R) (hx : x^3+x^2+2=0)
    {p N : ℕ} (hp : (p:R) = 0) (he : x^N=x)
    (hs : p=2 ∨ (p=3 ∧ (N=3 ∨ N=9)) ∨
      ((p=5 ∨ p=7 ∨ p=11 ∨ p=13) ∧ N=p)) :
    (2:R)=0 ∨ ((7:R)=0 ∧ x=2) := by
  rcases hs with rfl|⟨rfl,h⟩|⟨h,rfl⟩
  · exact Or.inl (by simpa using hp)
  · norm_num only [Nat.cast_ofNat] at hp
    have hh : x^9=x := by
      rcases h with rfl|rfl
      · rw [show (9:ℕ)=3*3 by decide,pow_mul,he,he]
      exact he
    exfalso
    apply one_ne_zero (α:=R)
    linear_combination (x^8-x^7-2*x^5+4*x^4-4*x^3+8*x^2-16*x+23)*hx +
      (-x^2+1)*hh + (-13*x^2+11*x-15)*hp
  rcases h with rfl|rfl|rfl|rfl <;> norm_num only [Nat.cast_ofNat] at hp
  · exfalso
    apply one_ne_zero (α:=R)
    linear_combination (-x^4-x^2+3*x-2)*hx + (x^2+x+1)*he + (x^2-x+1)*hp
  · refine Or.inr ⟨hp,?_⟩
    linear_combination (-3*x^6+x^5-x^4+7*x^3-9*x^2+11*x-22)*hx +
      (3*x^2+2*x)*he + (6*x^2-3*x+6)*hp
  · exfalso
    apply one_ne_zero (α:=R)
    linear_combination (3*x^9-x^8+x^7-7*x^6+9*x^5-11*x^4+25*x^3-43*x^2+65*x-115)*hx +
      (-3*x-2)*he + (18*x^2-12*x+21)*hp
  · exfalso
    apply one_ne_zero (α:=R)
    linear_combination (-3*x^12-3*x^11+6*x^10+6*x^8-18*x^7+18*x^6-30*x^5+
      66*x^4-102*x^3+162*x^2-294*x+501)*hx +
      (3*x^2+6*x-3)*he + (-63*x^2+45*x-77)*hp

theorem small_ideal (P : Ideal (𝓞 K)) (hP : P.IsPrime) (hne : P ≠ ⊥)
    (hN : P.absNorm < 16) : Submodule.IsPrincipal P := by
  let _ : P.IsMaximal := hP.isMaximal hne
  obtain ⟨p,n,hn,hm,hp,he⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  let _ : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  let q := Ideal.Quotient.mk P
  have hq : (p : 𝓞 K ⧸ P) = 0 := by
    have h : q (p:𝓞 K) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    rwa [map_natCast] at h
  have hx : q θ^3+q θ^2+2=0 := by
    simpa only [map_add,map_pow,map_ofNat,map_zero] using congrArg q cubic
  have hpow : q θ ^ P.absNorm = q θ := by
    rw [Ideal.absNorm_eq_natCard]
    let _ : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (by
      rw [← Ideal.absNorm_eq_natCard,he]; exact pow_ne_zero _ hp.ne_zero)
    let _ : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card _
  rcases classify _ hx hq hpow (small_primes hp hn he hN) with h2|⟨h7,hx2⟩
  · have hh : θ^2*(1+θ) ∈ P := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (θ^2*(1+θ)) = 0
      rw [map_mul,map_pow,map_add,map_one]
      linear_combination hx - h2
    rcases hP.mem_or_mem hh with h|h
    · exact via_prime P hP (hP.mem_of_pow_mem _ h) prime_theta
    · exact via_prime P hP h prime_succ
  have hh : α*δ ∈ P := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (α*δ) = 0
    simp only [alpha_delta,map_sub,map_add,map_mul,map_pow,map_neg,map_ofNat,hx2]
    linear_combination -h7
  rcases hP.mem_or_mem hh with h|h
  · exact via_prime P hP h prime_alpha
  · exact via_prime P hP h prime_delta

end Minkowski

theorem principal : IsPrincipalIdealRing (𝓞 K) := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hI hN
  have hlt : ((I : Ideal (𝓞 K)).absNorm:ℝ) < 16 := hN.trans_lt Minkowski.bound
  exact Minkowski.small_ideal _ hI (nonZeroDivisors.coe_ne_zero I) (by exact_mod_cast hlt)

end X29
end
