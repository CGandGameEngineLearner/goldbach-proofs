import New.BrumerStark.EisensteinConductor

/-!
# Specialization of the integral Hilbert Eisenstein coefficients

For a factorization a b = m the transfer formula (102) has only one possible
surviving summand: its smoothing divisor contains exactly the added primes
dividing a. The resulting product is the expansion of Dasgupta–Kakde's
Möbius combination in Definition 8.2. This argument includes characters
ramified at any subset of the added primes.
-/

noncomputable section
open scoped NumberField Classical
open DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient Finset

namespace New.BrumerStark

variable {F : Type} [Field F] [NumberField F]
variable {N n f : Ideal (𝓞 F)} {hN : N ≠ 0} {hn : n ≠ 0} {hf : f ≠ 0}

omit [NumberField F] in
private theorem support_ne_zero {T : Finset (Ideal (𝓞 F))} (hT : ∀ q ∈ T, Prime q) :
    primeProduct T ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hT q hq).ne_zero

private theorem restriction_eq_smoothing {S : Finset (Ideal (𝓞 F))} (hS : ∀ q ∈ S, Prime q)
    (e : N = primeProduct S * n) :
    rayRestriction hn hN (e ▸ dvd_mul_left n (primeProduct S)) = smoothingProjection hN hn hS e := by
  subst N
  rfl

private theorem raySmoothingValue_pairs {S : Finset (Ideal (𝓞 F))} (hS : ∀ q ∈ S, Prime q)
    (e : N = primeProduct S * n) (ψ : RayIdealClass F f hf →* ℂ)
    (hp : (rayCharacterOfGroupCharacter F f hf ψ.toHomUnits).IsPrimitive)
    (hfN : f ∣ N) (k : ℕ) {m : Ideal (𝓞 F)} (hm : m ≠ 0) :
    raySmoothingValue hN hn hS e (ψ.comp (rayRestriction hf hN hfN)) k m =
      ∑ p ∈ eisensteinPairs m, if primeProduct S ∣ p.1 ∧ IsCoprime p.1 n then
        (∏ q ∈ S, (1 - (q.absNorm : ℂ)^k)) * (rayWeight ψ p.1 * (p.2.absNorm : ℂ)^(k-1))
      else 0 := by
  let hd : n ∣ N := e ▸ dvd_mul_left n (primeProduct S)
  have hπ := restriction_eq_smoothing (hn := hn) (hN := hN) hS e
  unfold raySmoothingValue
  split_ifs with h
  · have hχ := (congrArg (MonoidHom.comp h.choose) hπ).trans h.choose_spec
    have hfn := (factors_rayRestriction_iff ψ hp hfN hd).mp ⟨h.choose, hχ⟩
    have heq : h.choose = ψ.comp (rayRestriction hf hn hfn) := by
      apply (MonoidHom.cancel_right (rayRestriction_surjective (hn := hn) (hN := hN) hd)).mp
      rw [MonoidHom.comp_assoc, rayRestriction_comp]
      exact hχ
    rw [heq, mul_assoc, weighted_levelShift_eisensteinCoeff _ _ (support_ne_zero hS) hm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [rayWeight_restrict, Ideal.isCoprime_iff_sup_eq]
    split_ifs <;> simp_all
  · have hfn : ¬f ∣ n := by
      intro hf'
      exact h ⟨ψ.comp (rayRestriction hf hn hf'), by rw [← hπ, MonoidHom.comp_assoc, rayRestriction_comp]⟩
    symm
    apply Finset.sum_eq_zero
    intro p _
    split_ifs with hs
    · have hnc : p.1 ⊔ f ≠ ⊤ := by
        intro hc
        have cop := (Ideal.isCoprime_iff_sup_eq.mpr hc).symm.of_isCoprime_of_dvd_right hs.1
        exact hfn (cop.dvd_of_dvd_mul_left (e ▸ hfN))
      simp [rayWeight, rayIdealClass_eq_none F f hf p.1 (Or.inr hnc)]
    · rfl

private theorem primeProduct_dvd_iff {S : Finset (Ideal (𝓞 F))} (hS : ∀ q ∈ S, Prime q)
    (a : Ideal (𝓞 F)) : primeProduct S ∣ a ↔ ∀ q ∈ S, q ∣ a :=
  ⟨fun hd _ hq ↦ (Finset.dvd_prod_of_mem id hq).trans hd, Finset.prod_primes_dvd _ hS⟩

private theorem surviving_divisor {S T : Finset (Ideal (𝓞 F))} (hT : ∀ q ∈ T, Prime q)
    (hST : S ⊆ T) (a n : Ideal (𝓞 F)) :
    (primeProduct S ∣ a ∧ IsCoprime a (primeProduct (T \ S) * n)) ↔
      S = T.filter (· ∣ a) ∧ IsCoprime a n := by
  rw [primeProduct_dvd_iff (fun q hq ↦ hT q (hST hq)), IsCoprime.mul_right_iff,
    primeProduct, IsCoprime.prod_right_iff, ← and_assoc]
  apply and_congr_left'
  constructor
  · rintro ⟨hd,hc⟩
    ext q
    rw [Finset.mem_filter]
    refine ⟨fun h ↦ ⟨hST h,hd q h⟩, fun ⟨ht,ha⟩ ↦ ?_⟩
    by_contra hs
    exact (coprime_prime_iff (hT q ht)).mp
      (Ideal.isCoprime_iff_sup_eq.mp (hc q (Finset.mem_sdiff.mpr ⟨ht,hs⟩))) ha
  · rintro rfl
    refine ⟨fun q hq ↦ (Finset.mem_filter.mp hq).2, fun q hq ↦ ?_⟩
    obtain ⟨ht, hs⟩ := Finset.mem_sdiff.mp hq
    exact Ideal.isCoprime_iff_sup_eq.mpr ((coprime_prime_iff (hT q ht)).mpr
      fun ha ↦ hs (Finset.mem_filter.mpr ⟨ht,ha⟩))

/-- The coefficient of a specialization of (102), as a single sum over the
factorizations of its Fourier index. The residual modulus cuts out exactly
the first factors meeting it. -/
theorem specialize_squarefreeRayEisensteinCoeff_primitive
    (n : Ideal (𝓞 F)) (hn : n ≠ 0) (T : Finset (Ideal (𝓞 F)))
    (hT : ∀ q ∈ T, Prime q) (hc : ∀ q ∈ T, IsCoprime q n)
    (ψ : RayIdealClass F f hf →* ℂ)
    (hp : (rayCharacterOfGroupCharacter F f hf ψ.toHomUnits).IsPrimitive)
    (hd : f ∣ primeProduct T * n) (k : ℕ) {m : Ideal (𝓞 F)} (hm : m ≠ 0) :
    MonoidAlgebra.lift ℤ ℂ _ (ψ.comp (rayRestriction hf (mul_ne_zero (support_ne_zero hT) hn) hd))
      (squarefreeRayEisensteinCoeff n hn T hT hc k m) =
      ∑ p ∈ eisensteinPairs m, if IsCoprime p.1 n then
        (∏ q ∈ T.filter (· ∣ p.1), (1 - (q.absNorm : ℂ)^k)) *
          (rayWeight ψ p.1 * (p.2.absNorm : ℂ)^(k-1)) else 0 := by
  rw [specialize_squarefreeRayEisensteinCoeff]
  simp_rw [raySmoothingValue_pairs _ _ ψ hp hd k hm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp_rw [surviving_divisor hT (Finset.mem_powerset.mp (Subtype.property _))]
  let term (S : Finset (Ideal (𝓞 F))) := if S = T.filter (· ∣ p.1) ∧ IsCoprime p.1 n then
    (∏ q ∈ S, (1 - (q.absNorm : ℂ)^k)) * (rayWeight ψ p.1 * (p.2.absNorm : ℂ)^(k-1)) else 0
  change ∑ s ∈ T.powerset.attach, term s.val = _
  rw [Finset.sum_attach]
  dsimp only [term]
  by_cases h : IsCoprime p.1 n
  · simp [h, Finset.filter_subset, Finset.sum_ite_eq']
  · simp [h]

/-- The coefficient of the scalar series of DK Definition 8.2. Each divisor
of the squarefree modulus contributes its Möbius sign, its norm to power k,
its character, and the coefficient of the degeneracy image. -/
def scalarSmoothedCoeff {R : Type*} [CommRing R] (ψ : RayIdealClass F n hn →* R)
    (T : Finset (Ideal (𝓞 F))) (k : ℕ) (m : Ideal (𝓞 F)) : R :=
  ∑ S ∈ T.powerset, (-1 : R)^S.card * ((primeProduct S).absNorm : R)^k *
    (rayWeight ψ (primeProduct S) * levelShift (primeProduct S) (eisensteinCoeff ψ k) m)

theorem scalarSmoothedCoeff_pairs {R : Type*} [CommRing R] (ψ : RayIdealClass F n hn →* R)
    (T : Finset (Ideal (𝓞 F))) (hT : ∀ q ∈ T, Prime q) (k : ℕ)
    {m : Ideal (𝓞 F)} (hm : m ≠ 0) :
    scalarSmoothedCoeff ψ T k m = ∑ p ∈ eisensteinPairs m,
      (∏ q ∈ T.filter (· ∣ p.1), (1 - (q.absNorm : R)^k)) *
        (rayWeight ψ p.1 * (p.2.absNorm : R)^(k-1)) := by
  let weight (S : Finset (Ideal (𝓞 F))) := ∏ q ∈ S, -((q.absNorm : R)^k)
  have hw (S : Finset (Ideal (𝓞 F))) :
      (-1 : R)^S.card * ((primeProduct S).absNorm : R)^k = weight S := by
    simp [weight, Finset.prod_neg, primeProduct, map_prod, Nat.cast_prod, Finset.prod_pow]
  unfold scalarSmoothedCoeff
  calc
    _ = ∑ S ∈ T.powerset, ∑ p ∈ eisensteinPairs m, if S ⊆ T.filter (· ∣ p.1) then
        weight S * (rayWeight ψ p.1 * (p.2.absNorm : R)^(k-1)) else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      have hsub := Finset.mem_powerset.mp hS
      have hpr (q) (hq : q ∈ S) := hT q (hsub hq)
      rw [hw, weighted_levelShift_eisensteinCoeff ψ k (support_ne_zero hpr) hm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      have hcond : primeProduct S ∣ p.1 ↔ S ⊆ T.filter (· ∣ p.1) := by
        rw [primeProduct_dvd_iff hpr]
        exact ⟨fun h q hq ↦ Finset.mem_filter.mpr ⟨hsub hq,h q hq⟩,
          fun h q hq ↦ (Finset.mem_filter.mp (h hq)).2⟩
      by_cases h : primeProduct S ∣ p.1 <;> simp [h, ← hcond]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_filter]
      have he : T.powerset.filter (· ⊆ T.filter (· ∣ p.1)) = (T.filter (· ∣ p.1)).powerset := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨And.right, fun h ↦ ⟨h.trans (Finset.filter_subset _ _), h⟩⟩
      rw [he, ← Finset.sum_mul, ← Finset.prod_one_add]
      simp only [sub_eq_add_neg]

/-- The primitive character at the least common multiple of its conductor
and the residual depletion level. -/
def depletedRayCharacter {R : Type*} [CommSemiring R] (ψ : RayIdealClass F f hf →* R)
    (n : Ideal (𝓞 F)) (hn : n ≠ 0) :
    RayIdealClass F (f ⊓ n) (Ideal.inf_ne_bot_of_ne_bot hf hn) →* R :=
  ψ.comp (rayRestriction hf _ (Ideal.dvd_iff_le.mpr inf_le_left))

theorem rayWeight_depleted {R : Type*} [CommSemiring R] (ψ : RayIdealClass F f hf →* R)
    (n : Ideal (𝓞 F)) (hn : n ≠ 0) (a : Ideal (𝓞 F)) :
    rayWeight (depletedRayCharacter ψ n hn) a =
      if IsCoprime a n then rayWeight ψ a else 0 := by
  rw [depletedRayCharacter, rayWeight_restrict]
  simp only [← Ideal.isCoprime_iff_sup_eq]
  by_cases hc : IsCoprime a f
  · have he : IsCoprime a (f ⊓ n) ↔ IsCoprime a n :=
      ⟨fun h ↦ h.of_isCoprime_of_dvd_right (Ideal.dvd_iff_le.mpr inf_le_right),
       fun h ↦ (hc.mul_right h).of_isCoprime_of_dvd_right (Ideal.dvd_iff_le.mpr Ideal.mul_le_inf)⟩
    simp only [he]
  · have hz : rayWeight ψ a = 0 := by
      simp [rayWeight, rayIdealClass_eq_none F _ hf a (Or.inr (hc ∘ Ideal.isCoprime_iff_sup_eq.mpr))]
    simp [hz]

/-- Evaluation of the integral family with a specified primitive inducer.
The level of the Euler depletion can contain repeated prime factors. -/
theorem specialize_squarefreeRayEisensteinCoeff_depleted
    (n : Ideal (𝓞 F)) (hn : n ≠ 0) (T : Finset (Ideal (𝓞 F)))
    (hT : ∀ q ∈ T, Prime q) (hc : ∀ q ∈ T, IsCoprime q n)
    (ψ : RayIdealClass F f hf →* ℂ)
    (hp : (rayCharacterOfGroupCharacter F f hf ψ.toHomUnits).IsPrimitive)
    (hd : f ∣ primeProduct T * n) (k : ℕ) {m : Ideal (𝓞 F)} (hm : m ≠ 0) :
    MonoidAlgebra.lift ℤ ℂ _ (ψ.comp (rayRestriction hf (mul_ne_zero (support_ne_zero hT) hn) hd))
      (squarefreeRayEisensteinCoeff n hn T hT hc k m) =
        scalarSmoothedCoeff (depletedRayCharacter ψ n hn) (T.filter (fun q ↦ ¬q ∣ f)) k m := by
  rw [specialize_squarefreeRayEisensteinCoeff_primitive n hn T hT hc ψ hp hd k hm,
    scalarSmoothedCoeff_pairs _ _ (fun q h ↦ hT q (Finset.mem_filter.mp h).1) _ hm]
  apply Finset.sum_congr rfl
  intro p _
  rw [rayWeight_depleted]
  split_ifs with h
  · by_cases hv : rayWeight ψ p.1 = 0
    · simp [hv]
    have hcop : IsCoprime p.1 f := by
      apply Ideal.isCoprime_iff_sup_eq.mpr
      by_contra hnf
      exact hv (by simp [rayWeight, rayIdealClass_eq_none F _ hf _ (Or.inr hnf)])
    have he : (T.filter (fun q ↦ ¬q ∣ f)).filter (· ∣ p.1) = T.filter (· ∣ p.1) := by
      ext q
      simp only [Finset.mem_filter]
      refine ⟨fun h ↦ ⟨h.1.1,h.2⟩, fun ⟨ht,hq⟩ ↦ ⟨⟨ht,?_⟩,hq⟩⟩
      exact fun hdvd ↦ (hT q ht).not_isUnit (hcop.isUnit_of_dvd' hq hdvd)
    simp only [he]
  · simp

/-- Specializing (102) gives precisely Definition 8.2 at every complex
character, with the added primes dividing the primitive conductor removed
and the residual primes depleted. No common-conductor premise is imposed
on the family of characters. -/
theorem exists_primitive_scalarSmoothed_specialization
    (n : Ideal (𝓞 F)) (hn : n ≠ 0) (T : Finset (Ideal (𝓞 F)))
    (hT : ∀ q ∈ T, Prime q) (hc : ∀ q ∈ T, IsCoprime q n)
    (χ : RayIdealClass F (primeProduct T * n) (mul_ne_zero (support_ne_zero hT) hn) →* ℂ) :
    ∃ (f : Ideal (𝓞 F)) (hf : f ≠ 0) (hd : f ∣ primeProduct T * n)
      (ψ : RayIdealClass F f hf →* ℂ),
      (rayCharacterOfGroupCharacter F f hf ψ.toHomUnits).IsPrimitive ∧
      ψ.comp (rayRestriction hf _ hd) = χ ∧ ∀ (k : ℕ) (m : Ideal (𝓞 F)), m ≠ 0 →
      MonoidAlgebra.lift ℤ ℂ _ χ (squarefreeRayEisensteinCoeff n hn T hT hc k m) =
        scalarSmoothedCoeff (depletedRayCharacter ψ n hn) (T.filter (fun q ↦ ¬q ∣ f)) k m := by
  obtain ⟨f,hf,hd,ψ,hp,rfl⟩ := exists_primitive_rayRestriction χ
  refine ⟨f,hf,hd,ψ,hp,rfl,fun k m hm ↦ ?_⟩
  exact specialize_squarefreeRayEisensteinCoeff_depleted n hn T hT hc ψ hp hd k hm

end New.BrumerStark
