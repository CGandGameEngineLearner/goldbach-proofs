import New.BrumerStark.RaySmoothingFactor

/-!
# Integral Fourier coefficients for a squarefree smoothing modulus

For a finite set of new ray primes, form the sum in Dasgupta–Kakde
(102) in the integral group ring of a single upper modulus. A divisor
contributes a transferred Eisenstein coefficient at its complementary
level. After character evaluation its contribution vanishes unless the
character descends to that level. For descending characters the order
of the joint inertia kernel cancels the smoothing denominator.
-/

noncomputable section

open scoped Classical NumberField
open DedekindZetaZeroFree.AbelianQuotient

namespace New.BrumerStark

variable {F : Type} [Field F] [NumberField F]

/-- The product ideal of a set of added primes. -/
abbrev primeProduct (T : Finset (Ideal (𝓞 F))) := ∏ q ∈ T, q

omit [NumberField F] in
private theorem primeProduct_ne_zero {T : Finset (Ideal (𝓞 F))} (hT : ∀ q ∈ T, Prime q) :
    primeProduct T ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hT q hq).ne_zero

private theorem primeProduct_coprime {T S : Finset (Ideal (𝓞 F))} (hT : ∀ q ∈ T, Prime q)
    (hS : S ⊆ T) {n : Ideal (𝓞 F)} (hc : ∀ q ∈ T, IsCoprime q n) :
    ∀ q ∈ S, IsCoprime q (primeProduct (T \ S) * n) := by
  intro q hq
  refine (IsCoprime.prod_right fun r hr ↦ ?_).mul_right (hc q (hS hq))
  obtain ⟨hrT,hrS⟩ := Finset.mem_sdiff.mp hr
  have hq' := hT q (hS hq)
  have hr' := hT r hrT
  let : q.IsMaximal := (Ideal.isPrime_of_prime hq').isMaximal hq'.ne_zero
  let : r.IsMaximal := (Ideal.isPrime_of_prime hr').isMaximal hr'.ne_zero
  exact Ideal.isCoprime_of_isMaximal (fun e ↦ hrS (e ▸ hq))

/-- Project from the common upper ray group to the complementary level
for a divisor of the squarefree extra modulus. -/
def smoothingProjection {N n : Ideal (𝓞 F)} (hN : N ≠ 0) (hn : n ≠ 0)
    {S : Finset (Ideal (𝓞 F))} (hS : ∀ q ∈ S, Prime q) (he : N = primeProduct S * n) :
    RayIdealClass F N hN →* RayIdealClass F n hn :=
  he ▸ rayProjection (primeProduct S) (primeProduct_ne_zero hS) n hn

private theorem smoothingProjection_surjective {N n : Ideal (𝓞 F)} (hN : N ≠ 0) (hn : n ≠ 0)
    {S : Finset (Ideal (𝓞 F))} (hS : ∀ q ∈ S, Prime q) (he : N = primeProduct S * n) :
    Function.Surjective (smoothingProjection hN hn hS he) := by
  subst N
  change Function.Surjective (rayProjection (primeProduct S) (primeProduct_ne_zero hS) n hn)
  exact ClassFieldTheory.rayClassIdealModulusProjection_surjective F _

private theorem smoothingProjection_factor {N n : Ideal (𝓞 F)} (hN : N ≠ 0) (hn : n ≠ 0)
    {S : Finset (Ideal (𝓞 F))} (hS : ∀ q ∈ S, Prime q) (he : N = primeProduct S * n)
    (hc : ∀ q ∈ S, IsCoprime q n) (k : ℕ) :
    ∃ b : ℤ, b * Nat.card (smoothingProjection hN hn hS he).ker =
      ∏ q ∈ S, (1 - (q.absNorm : ℤ)^k) := by
  subst N
  exact exists_squarefreeRaySmoothingFactor (h𝔫 := hn) S hS hc k

/-- One term of (102), indexed by the divisor `primeProduct S`. The
group ring is always that of the fixed upper modulus `N`. -/
def raySmoothingTerm {N n : Ideal (𝓞 F)} (hN : N ≠ 0) (hn : n ≠ 0)
    {S : Finset (Ideal (𝓞 F))} (hS : ∀ q ∈ S, Prime q) (he : N = primeProduct S * n)
    (hc : ∀ q ∈ S, IsCoprime q n) (k : ℕ) (m : Ideal (𝓞 F)) :
    MonoidAlgebra ℤ (RayIdealClass F N hN) :=
  let π := smoothingProjection hN hn hS he
  letI : Fintype π.ker := Fintype.ofFinite _
  (smoothingProjection_factor hN hn hS he hc k).choose •
    inertiaTransfer ℤ π (smoothingProjection_surjective hN hn hS he)
      (rayWeight (MonoidAlgebra.of ℤ (RayIdealClass F n hn)) (primeProduct S) *
        levelShift (primeProduct S) (groupRingEisensteinCoeff n hn k) m)

variable {N n : Ideal (𝓞 F)} {hN : N ≠ 0} {hn : n ≠ 0} {S : Finset (Ideal (𝓞 F))}
variable {hS : ∀ q ∈ S, Prime q} {he : N = primeProduct S * n}
variable (hc : ∀ q ∈ S, IsCoprime q n) (k : ℕ) (m : Ideal (𝓞 F))
variable {L : Type*} [CommRing L]

theorem raySmoothingTerm_ramified [IsDomain L] (χ : RayIdealClass F N hN →* L)
    (hr : χ.comp (smoothingProjection hN hn hS he).ker.subtype ≠ 1) :
    MonoidAlgebra.lift ℤ L _ χ (raySmoothingTerm hN hn hS he hc k m) = 0 := by
  let : Fintype (smoothingProjection hN hn hS he).ker := Fintype.ofFinite _
  simp only [raySmoothingTerm, map_zsmul, specialize_inertiaTransfer_ramified _ _ χ hr, smul_zero]

/-- Evaluation of each surviving divisor in the entire group ring. -/
theorem raySmoothingTerm_unramified (χ : RayIdealClass F n hn →* L) :
    MonoidAlgebra.lift ℤ L _ (χ.comp (smoothingProjection hN hn hS he))
        (raySmoothingTerm hN hn hS he hc k m) =
      (∏ q ∈ S, (1 - (q.absNorm : L)^k)) * rayWeight χ (primeProduct S) *
        levelShift (primeProduct S) (eisensteinCoeff χ k) m := by
  let π := smoothingProjection hN hn hS he
  let : Fintype π.ker := Fintype.ofFinite _
  let b := (smoothingProjection_factor hN hn hS he hc k).choose
  let ev := MonoidAlgebra.lift ℤ L _ χ
  have hb : (b : L) * (Fintype.card π.ker : L) = ∏ q ∈ S, (1 - (q.absNorm : L)^k) := by
    have h := congrArg (Int.castRingHom L) (smoothingProjection_factor hN hn hS he hc k).choose_spec
    simpa only [map_mul, map_prod, map_sub, map_pow, map_one, map_natCast, Int.coe_castRingHom,
      ← Nat.card_eq_fintype_card] using h
  have hw : ev (rayWeight (MonoidAlgebra.of ℤ _) (primeProduct S)) = rayWeight χ (primeProduct S) := by
    generalize primeProduct S = a
    cases h : rayIdealClass F n hn a <;> simp [ev, rayWeight, h]
  have hs : ev (levelShift (primeProduct S) (groupRingEisensteinCoeff n hn k) m) =
      levelShift (primeProduct S) (eisensteinCoeff χ k) m := by
    unfold levelShift
    split <;> simp [ev, specialize_groupRingEisensteinCoeff]
  unfold raySmoothingTerm
  rw [map_zsmul, specialize_inertiaTransfer_unramified]
  change b • (ev (_ * _) * _) = _
  rw [map_mul, hw, hs, zsmul_eq_mul, ← hb]
  ring

/-- The scalar coefficient of a divisor after specialization. The lower
character, if it exists, is unique since the ray projection is onto. -/
def raySmoothingValue (hN : N ≠ 0) (hn : n ≠ 0) (hS : ∀ q ∈ S, Prime q)
    (he : N = primeProduct S * n) (χ : RayIdealClass F N hN →* L) (k : ℕ) (m : Ideal (𝓞 F)) : L :=
  if desc : ∃ ψ : RayIdealClass F n hn →* L, ψ.comp (smoothingProjection hN hn hS he) = χ then
    (∏ q ∈ S, (1 - (q.absNorm : L)^k)) * rayWeight desc.choose (primeProduct S) *
      levelShift (primeProduct S) (eisensteinCoeff desc.choose k) m
  else 0

theorem specialize_raySmoothingTerm [IsDomain L] (χ : RayIdealClass F N hN →* L) :
    MonoidAlgebra.lift ℤ L _ χ (raySmoothingTerm hN hn hS he hc k m) =
      raySmoothingValue hN hn hS he χ k m := by
  let π := smoothingProjection hN hn hS he
  unfold raySmoothingValue
  split_ifs with h
  · conv_lhs => rw [← h.choose_spec]
    exact raySmoothingTerm_unramified hc k m h.choose
  · apply raySmoothingTerm_ramified
    intro hr
    apply h
    have hker : π.ker ≤ χ.toHomUnits.ker := by
      intro x hx
      apply Units.ext
      exact DFunLike.congr_fun hr (⟨x, hx⟩ : π.ker)
    let χ' := π.liftOfSurjective (smoothingProjection_surjective hN hn hS he) ⟨χ.toHomUnits, hker⟩
    refine ⟨(Units.coeHom L).comp χ', ?_⟩
    ext x
    change ((χ' (π x) : Lˣ) : L) = χ x
    exact congrArg Units.val (π.liftOfRightInverse_comp_apply _ _ ⟨χ.toHomUnits, hker⟩ x)

omit [NumberField F] in
private theorem split_primeProduct {T S : Finset (Ideal (𝓞 F))} (h : S ⊆ T)
    (n : Ideal (𝓞 F)) : primeProduct T * n = primeProduct S * (primeProduct (T \ S) * n) := by
  rw [← mul_assoc, mul_comm (primeProduct S), primeProduct, primeProduct, Finset.prod_sdiff h]

/-- The complete sum of integral coefficients in (102) for a squarefree
set of additional primes coprime to the fixed residual level. -/
def squarefreeRayEisensteinCoeff (n : Ideal (𝓞 F)) (hn : n ≠ 0) (T : Finset (Ideal (𝓞 F)))
    (hT : ∀ q ∈ T, Prime q) (hc : ∀ q ∈ T, IsCoprime q n) (k : ℕ) (m : Ideal (𝓞 F)) :
    MonoidAlgebra ℤ (RayIdealClass F (primeProduct T * n) (mul_ne_zero (primeProduct_ne_zero hT) hn)) :=
  ∑ s ∈ T.powerset.attach,
    let h := Finset.mem_powerset.mp s.property
    raySmoothingTerm _ (mul_ne_zero (primeProduct_ne_zero fun q hq ↦ hT q (Finset.mem_sdiff.mp hq).1) hn)
      (fun q hq ↦ hT q (h hq)) (split_primeProduct h n) (primeProduct_coprime hT h hc) k m

/-- All character evaluations of the integral squarefree family at once.
Only divisors through whose complementary level the character factors
survive; their weight is the product of the local smoothing factors. -/
theorem specialize_squarefreeRayEisensteinCoeff [IsDomain L] (n : Ideal (𝓞 F)) (hn : n ≠ 0)
    (T : Finset (Ideal (𝓞 F))) (hT : ∀ q ∈ T, Prime q) (hc : ∀ q ∈ T, IsCoprime q n)
    (χ : RayIdealClass F (primeProduct T * n) (mul_ne_zero (primeProduct_ne_zero hT) hn) →* L)
    (k : ℕ) (m : Ideal (𝓞 F)) :
    MonoidAlgebra.lift ℤ L _ χ (squarefreeRayEisensteinCoeff n hn T hT hc k m) =
      ∑ s ∈ T.powerset.attach,
        let h := Finset.mem_powerset.mp s.property
        raySmoothingValue _ (mul_ne_zero
          (primeProduct_ne_zero fun q hq ↦ hT q (Finset.mem_sdiff.mp hq).1) hn) (fun q hq ↦ hT q (h hq)) (split_primeProduct h n) χ k m := by
  simp only [squarefreeRayEisensteinCoeff, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply specialize_raySmoothingTerm

end New.BrumerStark
