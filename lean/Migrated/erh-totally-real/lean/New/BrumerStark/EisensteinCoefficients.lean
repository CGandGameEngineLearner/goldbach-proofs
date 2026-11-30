import DedekindZetaZeroFree.Arithmetic.Ideals.DivisorFinsets
import DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.IntegralIdealClassOperations
import ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassIdealModulusProjection
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Nonconstant coefficients of the Hilbert Eisenstein family

Dasgupta–Kakde, §7.4. The character is evaluated on the complementary
ideal, extended by zero at the level. Taking the tautological character
gives coefficients in the integral group ring of the narrow ray group.
-/

noncomputable section

open scoped NumberField Classical
open DedekindZetaZeroFree.AbelianQuotient DedekindZetaZeroFree.LargeSieve

namespace New.BrumerStark

variable {F : Type} [Field F] [NumberField F]
variable {𝔫 : Ideal (𝓞 F)} {h𝔫 : 𝔫 ≠ ⊥} {R : Type*} [CommSemiring R]

/-- Extend the narrow ray character by zero to ideals meeting the modulus. -/
def rayWeight (ψ : RayIdealClass F 𝔫 h𝔫 →* R) : Ideal (𝓞 F) →* R where
  toFun a := ((rayIdealClass F 𝔫 h𝔫 a).map ψ).getD 0
  map_one' := by simp [Ideal.one_eq_top]
  map_mul' a b := by
    rw [rayIdealClass_mul]
    cases rayIdealClass F 𝔫 h𝔫 a <;> cases rayIdealClass F 𝔫 h𝔫 b <;> simp

/-- Integral ideal pairs with product equal to `m / d`. The set is empty
when `d` does not divide `m`. Only nonzero Fourier indices are used. -/
private def factorPairs (d m : Ideal (𝓞 F)) : Finset (Ideal (𝓞 F) × Ideal (𝓞 F)) :=
  (idealDivisors m ×ˢ idealDivisors m).filter fun p ↦ d * (p.1 * p.2) = m

private theorem mem_factorPairs {d m a b : Ideal (𝓞 F)} (hm : m ≠ 0) :
    (a, b) ∈ factorPairs d m ↔ d * (a * b) = m := by
  simp only [factorPairs, Finset.mem_filter, Finset.mem_product, mem_idealDivisors hm]
  refine ⟨And.right, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · exact ⟨d * b, by rw [← h]; ac_rfl⟩
  · exact ⟨d * a, by rw [← h]; ac_rfl⟩

private def term (ψ : RayIdealClass F 𝔫 h𝔫 →* R) (k : ℕ)
    (p : Ideal (𝓞 F) × Ideal (𝓞 F)) : R :=
  rayWeight ψ p.1 * (Ideal.absNorm p.2 : R) ^ (k - 1)

/-- The coefficient at the nonzero ideal `m` of the level-depleted
Eisenstein family of parallel weight `k`. -/
def eisensteinCoeff (ψ : RayIdealClass F 𝔫 h𝔫 →* R) (k : ℕ) (m : Ideal (𝓞 F)) : R :=
  ∑ p ∈ factorPairs 1 m, term ψ k p

/-- Universal integral coefficient at an ideal of the totally real base. -/
def groupRingEisensteinCoeff (𝔫 : Ideal (𝓞 F)) (h𝔫 : 𝔫 ≠ ⊥) (k : ℕ) (m : Ideal (𝓞 F)) :
    MonoidAlgebra ℤ (RayIdealClass F 𝔫 h𝔫) :=
  eisensteinCoeff (MonoidAlgebra.of ℤ _) k m

/-- The divisor sum vanishes at the zero ideal. -/
@[simp] theorem eisensteinCoeff_zero (ψ : RayIdealClass F 𝔫 h𝔫 →* R) (k : ℕ) :
    eisensteinCoeff ψ k 0 = 0 := by
  simp [eisensteinCoeff,factorPairs,idealDivisors]

@[simp] theorem eisensteinCoeff_one (ψ : RayIdealClass F 𝔫 h𝔫 →* R) (k : ℕ) :
    eisensteinCoeff ψ k 1 = 1 := by
  have h : factorPairs (1 : Ideal (𝓞 F)) 1 = {(1,1)} := by
    ext ⟨a,b⟩
    simp only [factorPairs, Ideal.one_eq_top, idealDivisors_top, Finset.mem_filter,
      Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · exact And.left
    · rintro ⟨rfl,rfl⟩
      simp
  rw [eisensteinCoeff, h, Finset.sum_singleton]
  simp only [term, map_one, Nat.cast_one, one_pow, mul_one]

/-- Specializing coefficients commutes with forming the ideal-indexed expansion. -/
theorem map_eisensteinCoeff {S : Type*} [CommSemiring S] (f : R →+* S)
    (ψ : RayIdealClass F 𝔫 h𝔫 →* R) (k : ℕ) (m : Ideal (𝓞 F)) :
    f (eisensteinCoeff ψ k m) = eisensteinCoeff (f.toMonoidHom.comp ψ) k m := by
  simp only [eisensteinCoeff, map_sum]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ _
  cases h : rayIdealClass F 𝔫 h𝔫 a <;> simp [term, rayWeight, h]

private def leftShift (q : Ideal (𝓞 F)) (p : Ideal (𝓞 F) × Ideal (𝓞 F)) := (q * p.1, p.2)
private def rightShift (q : Ideal (𝓞 F)) (p : Ideal (𝓞 F) × Ideal (𝓞 F)) := (p.1, q * p.2)

private lemma leftShift_inj {q : Ideal (𝓞 F)} (hq : q ≠ 0) : Function.Injective (leftShift q) :=
  fun ⟨a,b⟩ ⟨c,d⟩ h ↦ by
    change (q * a,b) = (q * c,d) at h
    exact Prod.ext (mul_left_cancel₀ hq (Prod.mk.inj h).1) (Prod.mk.inj h).2

private lemma rightShift_inj {q : Ideal (𝓞 F)} (hq : q ≠ 0) : Function.Injective (rightShift q) :=
  fun ⟨a,b⟩ ⟨c,d⟩ h ↦ by
    change (a,q * b) = (c,q * d) at h
    exact Prod.ext (Prod.mk.inj h).1 (mul_left_cancel₀ hq (Prod.mk.inj h).2)

private lemma factorPairs_prime_mul {q m : Ideal (𝓞 F)} (hq : Prime q) (hm : m ≠ 0) :
    (factorPairs 1 m).image (leftShift q) ∪ (factorPairs 1 m).image (rightShift q) =
      factorPairs 1 (q * m) := by
  ext ⟨a, b⟩
  simp only [Finset.mem_union, Finset.mem_image, mem_factorPairs (mul_ne_zero hq.ne_zero hm), one_mul]
  constructor
  · rintro (⟨⟨x,y⟩, h, he⟩ | ⟨⟨x,y⟩, h, he⟩)
    · change (q*x,y) = (a,b) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simp [← (mem_factorPairs hm).mp h, mul_assoc]
    · change (x,q*y) = (a,b) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simp [← (mem_factorPairs hm).mp h, mul_left_comm]
  · intro h
    have hd : q ∣ a * b := ⟨m, h⟩
    rcases hq.dvd_or_dvd hd with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · refine Or.inl ⟨(x,b), (mem_factorPairs hm).mpr ?_, rfl⟩
      simpa using mul_left_cancel₀ hq.ne_zero (by simpa [mul_assoc] using h : q * (x * b) = q * m)
    · refine Or.inr ⟨(a,y), (mem_factorPairs hm).mpr ?_, rfl⟩
      simpa using mul_left_cancel₀ hq.ne_zero (by simpa [mul_left_comm] using h : q * (a * y) = q * m)

private lemma factorPairs_inter (q : Ideal (𝓞 F)) {m : Ideal (𝓞 F)} (hm : m ≠ 0) :
    (factorPairs 1 m).image (leftShift q) ∩ (factorPairs 1 m).image (rightShift q) =
      (factorPairs q m).image (leftShift q ∘ rightShift q) := by
  ext ⟨a,b⟩
  simp only [Finset.mem_inter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨x,y⟩, hxy, h₁⟩, ⟨⟨u,v⟩, _, h₂⟩⟩
    change (q*x,y) = (a,b) at h₁
    change (u,q*v) = (a,b) at h₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
    exact ⟨(x,v), (mem_factorPairs hm).mpr (by simpa [mul_left_comm] using (mem_factorPairs hm).mp hxy), rfl⟩
  · rintro ⟨⟨x,y⟩, h, he⟩
    change (q*x,q*y) = (a,b) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have H := (mem_factorPairs hm).mp h
    exact ⟨⟨(x,q*y), (mem_factorPairs hm).mpr (by simpa [mul_left_comm] using H), rfl⟩,
      ⟨(q*x,y), (mem_factorPairs hm).mpr (by simpa [mul_assoc] using H), rfl⟩⟩

private theorem term_left (ψ : RayIdealClass F 𝔫 h𝔫 →* R) (k : ℕ)
    (q : Ideal (𝓞 F)) (p : Ideal (𝓞 F) × Ideal (𝓞 F)) :
    term ψ k (leftShift q p) = rayWeight ψ q * term ψ k p := by
  simp [term, leftShift, mul_assoc]

private theorem term_right (ψ : RayIdealClass F 𝔫 h𝔫 →* R) (k : ℕ)
    (q : Ideal (𝓞 F)) (p : Ideal (𝓞 F) × Ideal (𝓞 F)) :
    term ψ k (rightShift q p) = (q.absNorm : R) ^ (k - 1) * term ψ k p := by
  simp [term, rightShift, mul_pow, mul_left_comm]

private theorem prime_recursion (ψ : RayIdealClass F 𝔫 h𝔫 →* R) (k : ℕ)
    {q m : Ideal (𝓞 F)} (hq : Prime q) (hm : m ≠ 0) :
    eisensteinCoeff ψ k (q * m) + rayWeight ψ q * (q.absNorm : R) ^ (k - 1) *
        ∑ p ∈ factorPairs q m, term ψ k p =
      (rayWeight ψ q + (q.absNorm : R) ^ (k - 1)) * eisensteinCoeff ψ k m := by
  have H := Finset.sum_union_inter (s₁ := (factorPairs 1 m).image (leftShift q))
    (s₂ := (factorPairs 1 m).image (rightShift q)) (f := term ψ k)
  rw [factorPairs_prime_mul hq hm, factorPairs_inter q hm,
    Finset.sum_image ((leftShift_inj hq.ne_zero).comp (rightShift_inj hq.ne_zero)).injOn,
    Finset.sum_image (leftShift_inj hq.ne_zero).injOn, Finset.sum_image (rightShift_inj hq.ne_zero).injOn] at H
  simpa only [Function.comp_apply, term_left, term_right, ← Finset.mul_sum, ← mul_assoc,
    add_mul, eisensteinCoeff] using H

/-- At indices prime to the Hecke prime the second summand of the Hecke
formula is absent. This includes the eigenvalue itself at the unit ideal. -/
theorem eisensteinCoeff_prime_mul_of_not_dvd (ψ : RayIdealClass F 𝔫 h𝔫 →* R) (k : ℕ)
    {q m : Ideal (𝓞 F)} (hq : Prime q) (hqm : ¬q ∣ m) :
    eisensteinCoeff ψ k (q * m) =
      (rayWeight ψ q + (q.absNorm : R) ^ (k - 1)) * eisensteinCoeff ψ k m := by
  have hm : m ≠ 0 := fun h ↦ hqm (h ▸ dvd_zero q)
  have h : factorPairs q m = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨a,b⟩ hab
    exact hqm ⟨a*b, ((mem_factorPairs hm).mp hab).symm⟩
  simpa [h] using prime_recursion ψ k hq hm

/-- Full prime-power Hecke recurrence, including indices divisible by `q`. -/
theorem eisensteinCoeff_prime_mul_mul (ψ : RayIdealClass F 𝔫 h𝔫 →* R) (k : ℕ)
    {q m : Ideal (𝓞 F)} (hq : Prime q) (hm : m ≠ 0) :
    eisensteinCoeff ψ k (q * (q * m)) + rayWeight ψ q * (q.absNorm : R) ^ (k - 1) *
        eisensteinCoeff ψ k m =
      (rayWeight ψ q + (q.absNorm : R) ^ (k - 1)) * eisensteinCoeff ψ k (q * m) := by
  have h : factorPairs q (q * m) = factorPairs 1 m := by
    ext ⟨a,b⟩
    rw [mem_factorPairs (mul_ne_zero hq.ne_zero hm), mem_factorPairs hm, one_mul]
    exact mul_right_inj' hq.ne_zero
  simpa only [h, eisensteinCoeff] using prime_recursion ψ k hq (mul_ne_zero hq.ne_zero hm)

/-- Every level prime acts on the formal Fourier expansion by its norm power. -/
theorem eisensteinCoeff_level_prime (ψ : RayIdealClass F 𝔫 h𝔫 →* R) (k : ℕ)
    {q m : Ideal (𝓞 F)} (hq : Prime q) (hlevel : q ∣ 𝔫) (hm : m ≠ 0) :
    eisensteinCoeff ψ k (q * m) = (q.absNorm : R) ^ (k - 1) * eisensteinCoeff ψ k m := by
  have hq' : q ⊔ 𝔫 ≠ ⊤ := by
    rw [sup_eq_left.mpr (Ideal.le_of_dvd hlevel), ← Ideal.one_eq_top]
    exact hq.ne_one
  have hz : rayWeight ψ q = 0 := by
    simp [rayWeight, rayIdealClass_eq_none F 𝔫 h𝔫 q (Or.inr hq')]
  simpa [hz] using prime_recursion ψ k hq hm

/-- Fourier action of the prime Hecke operator on nonconstant coefficients.
At a level prime the second term vanishes. -/
def primeHeckeCoeffs (ψ : RayIdealClass F 𝔫 h𝔫 →* R) (k : ℕ) (q : Ideal (𝓞 F))
    (c : Ideal (𝓞 F) → R) (m : Ideal (𝓞 F)) : R :=
  c (q * m) + if h : q ∣ m then rayWeight ψ q * (q.absNorm : R) ^ (k - 1) * c h.choose else 0

/-- The Eisenstein coefficients are eigenvectors for the Fourier action at
every nonzero ideal index, including indices divisible by the Hecke prime. -/
theorem primeHeckeCoeffs_eisenstein (ψ : RayIdealClass F 𝔫 h𝔫 →* R) (k : ℕ)
    {q m : Ideal (𝓞 F)} (hq : Prime q) (hm : m ≠ 0) :
    primeHeckeCoeffs ψ k q (eisensteinCoeff ψ k) m =
      (rayWeight ψ q + (q.absNorm : R) ^ (k - 1)) * eisensteinCoeff ψ k m := by
  unfold primeHeckeCoeffs
  split_ifs with h
  · have hn : h.choose ≠ 0 := fun hz ↦ hm (by rw [h.choose_spec, hz, mul_zero])
    simpa only [← h.choose_spec] using eisensteinCoeff_prime_mul_mul ψ k hq hn
  · simpa using eisensteinCoeff_prime_mul_of_not_dvd ψ k hq h

/-- Every character specialization of the universal integral coefficient
is the coefficient computed with that character. -/
theorem specialize_groupRingEisensteinCoeff {S : Type*} [CommRing S]
    (ψ : RayIdealClass F 𝔫 h𝔫 →* S) (k : ℕ) (m : Ideal (𝓞 F)) :
    MonoidAlgebra.lift ℤ S _ ψ (groupRingEisensteinCoeff 𝔫 h𝔫 k m) = eisensteinCoeff ψ k m := by
  change (MonoidAlgebra.lift ℤ S _ ψ).toRingHom (eisensteinCoeff _ k m) = _
  rw [map_eisensteinCoeff]
  congr 1
  ext g
  exact MonoidAlgebra.lift_of ψ g

/-- Forget the added factor of the finite modulus, retaining all real places. -/
def rayProjection (d : Ideal (𝓞 F)) (hd : d ≠ 0) (𝔫 : Ideal (𝓞 F)) (h𝔫 : 𝔫 ≠ 0) :
    RayIdealClass F (d * 𝔫) (mul_ne_zero hd h𝔫) →* RayIdealClass F 𝔫 h𝔫 :=
  ClassFieldTheory.rayClassIdealModulusProjection F (by
    rw [ClassFieldTheory.RayClassModulus.le_iff]
    refine ⟨fun v ↦ ?_, by simp⟩
    simp [UniqueFactorizationMonoid.normalizedFactors_mul hd h𝔫])

/-- Inflation through the actual ray class projection depletes exactly the
ideals meeting the added modulus. -/
theorem rayWeight_inflate (ψ : RayIdealClass F 𝔫 h𝔫 →* R)
    (d : Ideal (𝓞 F)) (hd : d ≠ 0) (a : Ideal (𝓞 F)) :
    rayWeight (ψ.comp (rayProjection d hd 𝔫 h𝔫)) a =
      if a ⊔ d = ⊤ then rayWeight ψ a else 0 := by
  let H := mul_ne_zero hd h𝔫
  by_cases h : a ⊔ d = ⊤
  · simp only [h, ↓reduceIte]
    have hc : a ⊔ (d * 𝔫) = a ⊔ 𝔫 := Ideal.sup_mul_eq_of_coprime_left h
    by_cases ha : a = ⊥ ∨ a ⊔ 𝔫 ≠ ⊤
    · simp [rayWeight, rayIdealClass_eq_none F 𝔫 h𝔫 a ha,
        rayIdealClass_eq_none F _ H a (by rwa [hc])]
    · push Not at ha
      simp only [rayWeight, MonoidHom.coe_mk, OneHom.coe_mk,
        rayIdealClass_eq_some F _ H a ha.1 (hc.trans ha.2),
        rayIdealClass_eq_some F 𝔫 h𝔫 a ha.1 ha.2, Option.map_some, Option.getD_some,
        MonoidHom.comp_apply]
      rfl
  · have hn : a ⊔ (d * 𝔫) ≠ ⊤ := fun e ↦ h (top_unique (e ▸ sup_le_sup_left Ideal.mul_le_left a))
    simp [rayWeight, h, rayIdealClass_eq_none F _ H a (Or.inr hn)]

lemma coprime_prime_iff {a q : Ideal (𝓞 F)} (hq : Prime q) :
    a ⊔ q = ⊤ ↔ ¬q ∣ a := by
  have hmax := (Ideal.isPrime_of_prime hq).isMaximal hq.ne_zero
  rw [Ideal.dvd_iff_le]
  constructor
  · intro h hle
    exact hmax.ne_top ((sup_eq_right.mpr hle).symm.trans h)
  · intro hn
    by_contra hne
    exact hn (le_sup_left.trans (hmax.eq_of_le hne le_sup_right).symm.le)

/-- The coefficient of the degeneracy operator at an ideal not divisible
by the shift is zero. -/
def levelShift (d : Ideal (𝓞 F)) (c : Ideal (𝓞 F) → R) (m : Ideal (𝓞 F)) : R :=
  if h : d ∣ m then c h.choose else 0

private theorem sum_factorPairs_shift (ψ : RayIdealClass F 𝔫 h𝔫 →* R) (k : ℕ)
    {d m : Ideal (𝓞 F)} (hd : d ≠ 0) (hm : m ≠ 0) :
    ∑ p ∈ factorPairs d m, term ψ k p = levelShift d (eisensteinCoeff ψ k) m := by
  unfold levelShift
  split_ifs with h
  · have hn : h.choose ≠ 0 := fun hz ↦ hm (by rw [h.choose_spec, hz, mul_zero])
    have hp : factorPairs d m = factorPairs 1 h.choose := by
      ext ⟨a,b⟩
      rw [mem_factorPairs hm, mem_factorPairs hn, one_mul]
      exact ⟨fun H ↦ mul_left_cancel₀ hd (H.trans h.choose_spec),
        fun H ↦ (congrArg (d * ·) H).trans h.choose_spec.symm⟩
    rw [hp, eisensteinCoeff]
  · have he : factorPairs d m = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨a,b⟩ hab
      exact h ⟨a*b, ((mem_factorPairs hm).mp hab).symm⟩
    simp [he]

/-- Recover the original Fourier expansion from the series depleted at
an additional prime and its old-level degeneracy image (DK, §8.3).
This also works at primes already dividing the modulus. -/
theorem eisensteinCoeff_depletion (ψ : RayIdealClass F 𝔫 h𝔫 →* R) (k : ℕ)
    {q m : Ideal (𝓞 F)} (hq : Prime q) (hm : m ≠ 0) :
    eisensteinCoeff (ψ.comp (rayProjection q hq.ne_zero 𝔫 h𝔫)) k m +
      rayWeight ψ q * levelShift q (eisensteinCoeff ψ k) m = eisensteinCoeff ψ k m := by
  let s := factorPairs 1 m
  have him : s.filter (fun p ↦ q ∣ p.1) = (factorPairs q m).image (leftShift q) := by
    ext ⟨a,b⟩
    simp only [s, Finset.mem_filter, Finset.mem_image, mem_factorPairs hm, one_mul]
    constructor
    · rintro ⟨h, ⟨x,rfl⟩⟩
      exact ⟨(x,b), by simpa [mul_assoc] using h, rfl⟩
    · rintro ⟨⟨x,y⟩, h, he⟩
      change (q*x,y) = (a,b) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨by simpa [mul_assoc] using h, dvd_mul_right q x⟩
  have hnew : eisensteinCoeff (ψ.comp (rayProjection q hq.ne_zero 𝔫 h𝔫)) k m =
      ∑ p ∈ s with ¬q ∣ p.1, term ψ k p := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    simp only [term, rayWeight_inflate, coprime_prime_iff hq]
    split_ifs <;> simp_all
  rw [hnew, ← sum_factorPairs_shift ψ k hq.ne_zero hm, Finset.mul_sum]
  simp_rw [← term_left]
  rw [← Finset.sum_image (leftShift_inj hq.ne_zero).injOn, ← him, add_comm,
    Finset.sum_filter_add_sum_filter_not]
  rfl

/-- Factorizations of the Fourier index, with the ray character evaluated on
the first factor and the norm power on the second. -/
abbrev eisensteinPairs (m : Ideal (𝓞 F)) := factorPairs 1 m

/-- Expand a degeneracy image on the same factorization set as the original
coefficient. This allows the smoothing sum to be evaluated one ideal pair at a time. -/
theorem weighted_levelShift_eisensteinCoeff (ψ : RayIdealClass F 𝔫 h𝔫 →* R)
    (k : ℕ) {d m : Ideal (𝓞 F)} (hd : d ≠ 0) (hm : m ≠ 0) :
    rayWeight ψ d * levelShift d (eisensteinCoeff ψ k) m =
      ∑ p ∈ eisensteinPairs m, if d ∣ p.1 then
        rayWeight ψ p.1 * (p.2.absNorm : R) ^ (k - 1) else 0 := by
  have him : (eisensteinPairs m).filter (fun p ↦ d ∣ p.1) =
      (factorPairs d m).image (leftShift d) := by
    ext ⟨a,b⟩
    simp only [eisensteinPairs, Finset.mem_filter, Finset.mem_image, mem_factorPairs hm, one_mul]
    constructor
    · rintro ⟨hab, x, rfl⟩
      exact ⟨(x,b), (mul_assoc _ _ _).symm.trans hab, rfl⟩
    · rintro ⟨⟨x,y⟩, hxy, he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (d*x,y) = (a,b) from he)
      exact ⟨(mul_assoc _ _ _).trans hxy, dvd_mul_right _ _⟩
  rw [← sum_factorPairs_shift ψ k hd hm, Finset.mul_sum, ← Finset.sum_filter, him,
    Finset.sum_image (leftShift_inj hd).injOn]
  exact Finset.sum_congr rfl fun p _ ↦ (term_left ψ k d p).symm

end New.BrumerStark
