import New.BrumerStark.HilbertExpansionUnique
import New.BrumerStark.HilbertHeckeNumberField
import New.BrumerStark.PrimitiveEisensteinSmoothing
import New.BrumerStark.CharacterFourierInterpolation
import New.BrumerStark.RayLevelLValue

/-!
# The ordinary cuspidal family required by Dasgupta–Kakde (105)–(107)

The outputs below register the T2 existence target at a fixed high weight.
The inputs at a point are level, parallel weight and finite character.
The eigenvalues are normalized coefficients of an actual marked cusp form.
The family is allowed to be a linear combination of ordinary eigenforms and
their tame level shifts. Its simultaneous congruence is in the character
group ring: there is one quotient coefficient for all characters.

References: Dasgupta–Kakde, *On the Brumer–Stark conjecture*, §§7.1, 7.2,
8.3–8.5. The arithmetic data here are taken after the reductions of §4.1,
including removal of the smoothing primes over p.
-/

noncomputable section

open scoped Classical NumberField nonZeroDivisors
open NumberField FractionalIdeal DedekindZetaZeroFree.AbelianQuotient
open DedekindZetaZeroFree DedekindZetaZeroFree.Hecke.Theta DedekindZetaZeroFree.LargeSieve

namespace New.BrumerStark.OrdinaryFamily

variable {F : Type} [Field F] [NumberField F]
local notation "FI" => FractionalIdeal (𝓞 F)⁰ F
local notation "Idl" => Ideal (𝓞 F)

/-- Prime divisors, with multiplicities removed. -/
def primeSupport (n : Idl) : Finset Idl :=
  (UniqueFactorizationMonoid.normalizedFactors n).toFinset

/-- All primes above the rational prime p, including ramified ones. -/
def above (F : Type) [Field F] [NumberField F] (p : ℕ) : Finset (Ideal (𝓞 F)) :=
  primeSupport (Ideal.span {(p : 𝓞 F)})

section ClassicalForms

variable [IsTotallyReal F]
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "Form" => Submodule (𝓞 F) (EmbSpace (realEmb F)) → EmbSpace (realEmb F) → ℂ

/-- The parallel weight slash operation of §7.2.1. It is used only for
matrices whose determinant is positive at each real embedding. -/
def slash (k : ℕ) (A : Matrix (Fin 2) (Fin 2) F) (f : (V → ℂ) → ℂ) (z : V → ℂ) : ℂ :=
  let σ := realEmb F
  let den (v : V) := (σ v (A 1 0) : ℂ) * z v + (σ v (A 1 1) : ℂ)
  (((Algebra.norm ℚ A.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
    (∏ v, den v)⁻¹ ^ k *
      f (fun v ↦ ((σ v (A 0 0) : ℂ) * z v + (σ v (A 0 1) : ℂ)) / den v)

/-- Genuine cuspidality in (89). Every component is holomorphic, and after
every cusp change its expansion is supported on strictly positive lattice
frequencies. This includes holomorphy at the cusps when F = ℚ. -/
def cuspidal (k : ℕ) (Φ : Form) : Prop :=
  ∀ 𝔞 : FIˣ, let f := fun z ↦ Φ (chartLattice (realEmb F) 𝔞.val 1 z) (oneVec (realEmb F))
    DifferentiableOn ℂ f (hilbertTube V) ∧
    ∀ A : Matrix (Fin 2) (Fin 2) F, (∀ v, 0 < realEmb F v A.det) →
      ∃ (J : FIˣ) (b : F → ℂ), HasExpansion (realEmb F) (slash k A f) b ∧
        ∀ ξ, b ξ ≠ 0 → ξ ∈ J.val ∧ ∀ v, 0 < realEmb F v ξ

/-- A marked cusp form with the specified finite character and normalized
ideal coefficients. The chart uses the inverse different at the real places. -/
def hasCuspCoefficients (n : Idl) (k : ℕ) (ψ : Idl → ℂ) (a : Idl → ℂ) (Φ : Form) : Prop :=
  cuspidal k Φ ∧ ∃ c : FI → ℂ,
    IsLevelForm (realEmb F) n (FractionalIdeal.dual ℤ ℚ (1 : FI)) k
      (fun q ↦ ψ q * (q.absNorm : ℂ)^k) Φ c 0 ∧
    ∀ m : Idl, m ≠ 0 → c m = a m

/-- A nonzero Fourier coefficient rules out the zero marked form. The
uniqueness theorem is applied on the chart of the given integral ideal. -/
theorem form_ne_zero_of_coefficient {N : Idl} {k : ℕ} {ψ a : Idl → ℂ} {Φ : Form}
    (hΦ : hasCuspCoefficients N k ψ a Φ) {m : Idl} (hm : m ≠ 0) (ha : a m ≠ 0) : Φ ≠ 0 := by
  rintro rfl
  obtain ⟨c,hc,he⟩ := hΦ.2
  let D := FractionalIdeal.dual ℤ ℚ (1 : FI)
  have hzero : IsLevelForm (realEmb F) N D k (fun q ↦ ψ q * (q.absNorm : ℂ)^k)
      (0 : Form) 0 0 := by
    refine ⟨by intros; rfl, by intros; simp, by intros; simp, ?_⟩
    intro A hA z hz
    simp [stdCoeff]
  obtain ⟨q,hq,_⟩ := Ideal.exists_le_maximal (⊥ : Idl) bot_ne_top
  have hq0 := Ring.ne_bot_of_isMaximal_of_not_isField hq (RingOfIntegers.not_isField F)
  let : Finite (𝓞 F ⧸ q) := q.finiteQuotientOfFreeOfNeBot hq0
  have h := IsLevelForm.coeff_unique (realEmb F) q hq0 (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
    (fun _ h ↦ mem_dual_mul_inv_iff F h) hc hzero hm
  exact ha ((he m hm).symm.trans h)

/-- A normalized ordinary stabilized classical point as read by T3. At an
ordinary prime the coefficient at that very prime is the U eigenvalue and a
p-adic unit. The Hecke identities are required on each actual chart. -/
def stabilizedPoint {K : Type*} [NormedField K] (ι : K →+* ℂ)
    (p k : ℕ) (N : Idl) (ψ : Idl → ℂ) (a : Idl → K) : Prop :=
  a 1 = 1 ∧ (∀ m : Idl, m ≠ 0 → ‖a m‖ ≤ 1) ∧ ∃ Φ : Form, hasCuspCoefficients N k ψ (fun m ↦ ι (a m)) Φ ∧
    (∀ q : Idl, Prime q → ¬q ∣ N → ∀ (A : FIˣ) z, z ∈ hilbertTube V →
      let L := chartLattice (realEmb F) A.val 1 z
      let e := oneVec (realEmb F)
      heckeT (realEmb F) (q.absNorm : ℂ)⁻¹ q Φ L e = ι (a q) * Φ L e) ∧
    ∀ q ∈ above F p, q ∣ N ∧ ‖a q‖ = 1 ∧ ∀ (A : FIˣ) z, z ∈ hilbertTube V →
      let L := chartLattice (realEmb F) A.val 1 z
      let e := oneVec (realEmb F)
      heckeU (realEmb F) (q.absNorm : ℂ)⁻¹ q Φ L e = ι (a q) * Φ L e

/-- The finite ordinary oldform expansion from DK §8.5. The same levels,
tame shifts, stabilized systems and scalars enter the membership test for a
localized constituent. -/
def oldformSum {K : Type*} [NormedField K] (ι : K →+* ℂ)
    (p k : ℕ) (N : Idl) (ψ : Idl → ℂ) (a : Idl → K) {d : ℕ}
    (level shift : Fin d → Idl) (eigen : Fin d → Idl → K) (u : Fin d → K) : Prop :=
  (∀ j, level j * shift j ∣ N ∧ IsCoprime (shift j) (Ideal.span {(p : 𝓞 F)}) ∧
    stabilizedPoint ι p k (level j) ψ (eigen j)) ∧
  ∀ m : Idl, m ≠ 0 → a m = ∑ j, u j * levelShift (shift j) (eigen j) m

/-- A scalar specialization of the ordinary family. Its cuspidal realization
and decomposition into ordinary oldforms use the same coefficients. -/
def ordinaryExpansion {K : Type*} [NormedField K] (ι : K →+* ℂ)
    (p k : ℕ) (N : Idl) (ψ : Idl → ℂ) (a : Idl → K) : Prop :=
  (∃ Φ : Form, hasCuspCoefficients N k ψ (fun m ↦ ι (a m)) Φ) ∧
  ∃ (d : ℕ) (level shift : Fin d → Idl) (eigen : Fin d → Idl → K) (u : Fin d → K),
    oldformSum ι p k N ψ a level shift eigen u

/-- A stabilized system actually occurring in the indicated specialization.
All summands with equal normalized coefficients are collected before testing
for nonvanishing, including repeated tame oldform shifts. -/
def supportsPoint {K : Type*} [NormedField K] (ι : K →+* ℂ)
    (p k : ℕ) (N : Idl) (ψ : Idl → ℂ) (a point : Idl → K) : Prop :=
  ∃ (d : ℕ) (level shift : Fin d → Idl) (eigen : Fin d → Idl → K) (u : Fin d → K),
    oldformSum ι p k N ψ a level shift eigen u ∧
    ∃ m : Idl, m ≠ 0 ∧ (∑ j ∈ Finset.univ.filter (fun j ↦ (fun m : Idl⁰ ↦ eigen j m.val) = fun m ↦ point m.val),
      u j * levelShift (shift j) (eigen j) m) ≠ 0

omit [IsTotallyReal F] in
/-- If a coefficient is nonzero, some stabilized eigensystem contributes a
nonzero total to it after all its oldform shifts have been collected. -/
theorem exists_supportedPoint_of_coefficient {K : Type*} [NormedField K] {ι : K →+* ℂ}
    {p k : ℕ} {N : Idl} {ψ : Idl → ℂ} {a : Idl → K} (h : ordinaryExpansion ι p k N ψ a)
    {m : Idl} (hm : m ≠ 0) (ha : a m ≠ 0) : ∃ point, supportsPoint ι p k N ψ a point := by
  obtain ⟨d,level,shift,eigen,u,hs⟩ := h.2
  let key (j : Fin d) := fun m : Idl⁰ ↦ eigen j m.val
  let S := Finset.univ.image key
  let term (j : Fin d) := u j * levelShift (shift j) (eigen j) m
  have ht : ∑ e ∈ S, ∑ j ∈ Finset.univ.filter (fun j ↦ key j = e), term j = a m := by
    rw [hs.2 m hm]
    exact Finset.sum_fiberwise_of_maps_to (fun j hj ↦ Finset.mem_image_of_mem _ hj) _
  obtain ⟨e, heS, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ht.symm ▸ ha)
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp heS
  exact ⟨eigen j, d, level, shift, eigen, u, hs, m, hm, he⟩

end ClassicalForms

variable {n : Ideal (𝓞 F)} {hn : n ≠ 0}

/-- Finite conductor of the primitive narrow ray character inducing η. -/
def conductor (η : RayIdealClass F n hn →* ℂ) : Idl :=
  (exists_primitive_rayRestriction η).choose

theorem conductor_ne (η : RayIdealClass F n hn →* ℂ) : conductor η ≠ 0 :=
  (exists_primitive_rayRestriction η).choose_spec.choose

/-- The primitive narrow ray character inducing the supplied character. -/
def primitiveChar (η : RayIdealClass F n hn →* ℂ) :
    RayIdealClass F (conductor η) (conductor_ne η) →* ℂ :=
  (exists_primitive_rayRestriction η).choose_spec.choose_spec.choose_spec.choose

/-- P as a set suffices for Euler factors and depletion. -/
abbrev atLevel (p : ℕ) (n : Idl) := (above F p).filter (· ∣ n)

/-- Evaluation of Θ# at η. The non-p primes in n are precisely Σ′ after
the reduction of §4.1. Ramified factors have character value zero. -/
def thetaValue (p : ℕ) (η : RayIdealClass F n hn →* ℂ) : ℂ :=
  let ρ := primitiveChar η
  entireRayHeckeL F (rayCharacterOfGroupCharacter
    F (conductor η) (conductor_ne η) ρ.toHomUnits) 0 *
    (∏ q ∈ atLevel p n, (1 - rayWeight ρ q)) *
    ∏ q ∈ primeSupport n \ above F p, (1 - (q.absNorm : ℂ) * rayWeight ρ q)

/-- The ratio in 8.16 uses the inverse character, before applying #. -/
def ratioValue (k : ℕ) (η : RayIdealClass F n hn →* ℂ) : ℂ :=
  let ρ := primitiveChar η
  let L := entireRayHeckeL F (rayCharacterOfGroupCharacter
    F (conductor η) (conductor_ne η) ρ.toHomUnits⁻¹)
  L (1 - k) / L 0

/-- The scalar W of Definition 8.2, using the primitive conductor of the
chosen character. P is depleted even if that character is unramified there. -/
def modified (p k : ℕ) (η : RayIdealClass F n hn →* ℂ) : Idl → ℂ :=
  let P := atLevel p n
  let hP : primeProduct P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq ↦ by
    have h := (Finset.mem_filter.mp hq).1
    exact (UniqueFactorizationMonoid.prime_of_normalized_factor q
      (Multiset.mem_toFinset.mp h)).ne_zero
  let ρ := depletedRayCharacter (primitiveChar η) (primeProduct P) hP
  scalarSmoothedCoeff ρ ((primeSupport n \ above F p).filter (fun q ↦ ¬q ∣ conductor η)) k

/-- The product of the degeneracy operators 1 − β(q)V_q on ideal coefficients. -/
def removeRoots {R : Type*} [CommRing R] (S : Finset Idl) (β : Idl → R)
    (c : Idl → R) (m : Idl) : R :=
  ∑ t ∈ S.powerset, (∏ q ∈ t, -β q) * levelShift (primeProduct t) c m

/-- The target of (105) and (107) for one character specialization. -/
def comparison (p k : ℕ) (η χ : RayIdealClass F n hn →* ℂ) (x : ℂ) : Idl → ℂ :=
  let P := atLevel p n
  let P' := above F p \ P
  let P'' := P'.filter fun q ↦ rayWeight χ q ≠ 1
  if P = ∅ ∧ P' ≠ P'' then
    fun m ↦ x * modified p 1 η m -
      removeRoots P' (fun q ↦ (q.absNorm : ℂ)^(k-1)) (modified p k η) m
  else
    removeRoots P'' (rayWeight η) (modified p 1 η)

private theorem primeSupport_prime (n : Idl) {q : Idl} (hq : q ∈ primeSupport n) : Prime q :=
  UniqueFactorizationMonoid.prime_of_normalized_factor q (Multiset.mem_toFinset.mp hq)

/-- At a layer whose conductor is supported above p, the theta scalar uses
the ordinary imprimitive value on that conductor. Changing from the common
conductor to the smoothed level introduces the norm-weighted tame factors. -/
theorem thetaValue_eq_levelValue {c : Idl} {hc : c ≠ 0} (hd : c ∣ n)
    (η₀ : RayIdealClass F c hc →* ℂ) (p : ℕ) (hP : atLevel p n = primeSupport c) :
    thetaValue p (η₀.comp (rayRestriction hc hn hd)) =
      entireRayHeckeL F (rayCharacterOfGroupCharacter F c hc η₀.toHomUnits) 0 *
        ∏ q ∈ primeSupport n \ above F p, (1 - (q.absNorm : ℂ) * rayWeight η₀ q) := by
  let η := η₀.comp (rayRestriction hc hn hd)
  let f := conductor η
  let ρ := primitiveChar η
  have hf : f ≠ 0 := conductor_ne η
  have hfn : f ∣ n := (exists_primitive_rayRestriction η).choose_spec.choose_spec.choose
  have hp := (exists_primitive_rayRestriction η).choose_spec.choose_spec.choose_spec.choose_spec
  change (rayCharacterOfGroupCharacter F f hf ρ.toHomUnits).IsPrimitive ∧
    ρ.comp (rayRestriction hf hn hfn) = η at hp
  have hfc := (factors_rayRestriction_iff ρ hp.1 hfn hd).mp ⟨η₀,hp.2.symm⟩
  have e : ρ.comp (rayRestriction hf hc hfc) = η₀ := by
    apply MonoidHom.ext
    intro g
    obtain ⟨b,rfl⟩ := rayRestriction_surjective (hn := hc) (hN := hn) hd g
    change ρ (((rayRestriction hf hc hfc).comp (rayRestriction hc hn hd)) b) = η b
    rw [rayRestriction_comp]
    exact DFunLike.congr_fun hp.2 b
  have hw (a : Idl) : rayWeight η₀ a = if a ⊔ c = ⊤ then rayWeight ρ a else 0 := by
    rw [← e,rayWeight_restrict]
  have hχ (a : Idl) : rayCharacterOfGroupCharacter F c hc η₀.toHomUnits a =
      if a = ⊥ ∨ a ⊔ c ≠ ⊤ then 0 else rayCharacterOfGroupCharacter F f hf ρ.toHomUnits a := by
    by_cases h : a = ⊥
    · exact ((rayCharacterOfGroupCharacter F c hc η₀.toHomUnits).eq_zero_iff' a).mpr
        (Or.inl h) |>.trans (ite_eq_left (Or.inl h)).symm
    · simp only [rayCharacterOfGroupCharacter_eq_weight,hw,h,false_or]
      by_cases cop : a ⊔ c = ⊤ <;> simp [cop]
  have hL := entireRayHeckeL_zero_of_induced hc hf hfc _ _ hχ
  simp only [rayCharacterOfGroupCharacter_eq_weight] at hL
  change (entireRayHeckeL F (rayCharacterOfGroupCharacter F f hf ρ.toHomUnits) 0 *
    (∏ q ∈ atLevel p n, (1 - rayWeight ρ q))) * _ = _
  rw [hP]
  rw [hL]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  obtain ⟨hqN,hqa⟩ := Finset.mem_sdiff.mp hq
  have hpq := primeSupport_prime n hqN
  have hqc : ¬q ∣ c := by
    intro h
    have hm : q ∈ primeSupport c := Multiset.mem_toFinset.mpr
      ((Ideal.mem_normalizedFactors_iff hc).mpr ⟨(Ideal.prime_iff_isPrime hpq.ne_zero).mp hpq,Ideal.dvd_iff_le.mp h⟩)
    exact hqa (Finset.mem_filter.mp (hP ▸ hm)).1
  have cop := (sup_comm q c).trans ((coprime_prime_iff hpq).mpr hqc)
  rw [hw,ite_eq_left cop]

/-- With one auxiliary smoothing prime away from p and a p-primary layer
conductor, the change of level supplies precisely its norm-weighted factor. -/
theorem thetaValue_single_smoothing {c q : Idl} (hc : c ≠ 0) (hq : Prime q) (p : ℕ)
    (hcP : primeSupport c ⊆ above F p) (hqP : q ∉ above F p)
    (η : RayIdealClass F c hc →* ℂ) :
    thetaValue p (η.comp (rayRestriction hc (mul_ne_zero hc hq.ne_zero) (dvd_mul_right c q))) =
      entireRayHeckeL F (rayCharacterOfGroupCharacter F c hc η.toHomUnits) 0 *
        (1 - (q.absNorm : ℂ) * rayWeight η q) := by
  have hsup : primeSupport (c*q) = insert q (primeSupport c) := by
    simp [primeSupport,UniqueFactorizationMonoid.normalizedFactors_mul hc hq.ne_zero,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hq.irreducible]
  have hat : atLevel p (c*q) = primeSupport c := by
    ext a
    constructor
    · intro h
      obtain ⟨ha,hd⟩ := Finset.mem_filter.mp h
      have hap := primeSupport_prime _ ha
      rcases hap.dvd_mul.mp hd with h | h
      · exact Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff hc).mpr
          ⟨Ideal.isPrime_of_prime hap,Ideal.dvd_iff_le.mp h⟩)
      · exact (hqP ((associated_iff_eq.mp (hap.associated_of_dvd hq h)) ▸ ha)).elim
    · intro h
      exact Finset.mem_filter.mpr ⟨hcP h, (Ideal.dvd_iff_le.mpr
        ((Ideal.mem_normalizedFactors_iff hc).mp (Multiset.mem_toFinset.mp h)).2).trans (dvd_mul_right c q)⟩
  have haway : primeSupport (c*q) \ above F p = {q} := by
    ext a
    simp only [hsup,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    exact ⟨fun ⟨h,ha⟩ ↦ h.resolve_right (fun hc ↦ ha (hcP hc)), fun h ↦ ⟨Or.inl h,h ▸ hqP⟩⟩
  rw [thetaValue_eq_levelValue _ η p hat,haway,Finset.prod_singleton]

omit [NumberField F] in
private theorem levelShift_one {R : Type*} [CommRing R] (c : Idl → R) (m : Idl) :
    levelShift 1 c m = c m := by
  unfold levelShift
  split_ifs with hd
  · exact congrArg c (by simp)
  · exact (hd (one_dvd _)).elim

private theorem levelShift_self {R : Type*} [CommRing R] (c : Idl → R) {m : Idl} (hm : m ≠ 0) :
    levelShift m c m = c 1 := by
  unfold levelShift
  split_ifs with hd
  · exact congrArg c (mul_left_cancel₀ hm (hd.choose_spec.symm.trans (mul_one _).symm))
  · exact (hd (dvd_refl _)).elim

omit [NumberField F] in
private theorem levelSum_support {R : Type*} [CommRing R] (S : Finset Idl) (m : Idl)
    (weight : Finset Idl → R) (c : Idl → R) :
    ∑ s ∈ S.powerset, weight s * levelShift (primeProduct s) c m =
      ∑ s ∈ (S.filter (· ∣ m)).powerset, weight s * levelShift (primeProduct s) c m := by
  symm
  apply Finset.sum_subset (Finset.powerset_mono.mpr (Finset.filter_subset _ _))
  intro s hs h
  have hnd : ¬primeProduct s ∣ m := by
    intro hd
    apply h
    exact Finset.mem_powerset.mpr fun q hq ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mp hs hq, (Finset.dvd_prod_of_mem id hq).trans hd⟩
  simp [levelShift, hnd]

theorem scalarSmoothed_off {R : Type*} [CommRing R] (η : RayIdealClass F n hn →* R)
    (S : Finset Idl) (k : ℕ) {m : Idl} (hm : ∀ q ∈ S, ¬q ∣ m) :
    scalarSmoothedCoeff η S k m = eisensteinCoeff η k m := by
  have hf : S.filter (· ∣ m) = ∅ :=
    Finset.filter_eq_empty_iff.mpr hm
  unfold scalarSmoothedCoeff
  simp only [← mul_assoc]
  rw [levelSum_support, hf]
  simp only [Finset.powerset_empty, Finset.sum_singleton, primeProduct, Finset.prod_empty,
    Finset.card_empty, pow_zero, map_one, Nat.cast_one, one_pow, one_mul, levelShift_one]

/-- The common-level modified Eisenstein system has unit ideal coefficient one. -/
theorem modified_one (p k : ℕ) (η : RayIdealClass F n hn →* ℂ) :
    modified p k η 1 = 1 := by
  unfold modified
  rw [scalarSmoothed_off, eisensteinCoeff_one]
  intro q hq hdiv
  have hmem := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
  exact (primeSupport_prime n hmem).not_isUnit (isUnit_of_dvd_one hdiv)

/-- Induced and primitive diamond readings agree on ideals coprime to the common level. -/
theorem primitiveWeight_eq_of_coprime (η : RayIdealClass F n hn →* ℂ) {I : Idl}
    (hI : I ⊔ n = ⊤) : rayWeight (primitiveChar η) I = rayWeight η I := by
  have hd : conductor η ∣ n := (exists_primitive_rayRestriction η).choose_spec.choose_spec.choose
  have he : (primitiveChar η).comp (rayRestriction (conductor_ne η) hn hd) = η :=
    (exists_primitive_rayRestriction η).choose_spec.choose_spec.choose_spec.choose_spec.2
  calc rayWeight (primitiveChar η) I =
      rayWeight ((primitiveChar η).comp (rayRestriction (conductor_ne η) hn hd)) I := by
        rw [rayWeight_restrict, ite_eq_left hI]
    _ = rayWeight η I := congrArg (fun ρ ↦ rayWeight ρ I) he

private theorem primitiveWeight_eq (η : RayIdealClass F n hn →* ℂ) {q : Idl}
    (hq : Prime q) (hqn : ¬q ∣ n) : rayWeight (primitiveChar η) q = rayWeight η q :=
  primitiveWeight_eq_of_coprime η ((sup_comm _ _).trans ((coprime_prime_iff hq).mpr hqn))

private theorem modified_prime (p k : ℕ) (η : RayIdealClass F n hn →* ℂ)
    (hP : atLevel p n = ∅) {q : Idl} (hq : q ∈ above F p) :
    modified p k η q = rayWeight η q + (q.absNorm : ℂ)^(k-1) := by
  have hprime := primeSupport_prime _ hq
  have hqn : ¬ q ∣ n := fun h ↦ by
    have hm : q ∈ atLevel p n := Finset.mem_filter.mpr ⟨hq,h⟩
    simp only [hP, Finset.notMem_empty] at hm
  unfold modified
  rw [scalarSmoothed_off]
  · have hP0 : primeProduct (atLevel p n) ≠ 0 := by simp [hP, primeProduct]
    have heis := eisensteinCoeff_prime_mul_of_not_dvd
      (depletedRayCharacter (primitiveChar η) (primeProduct (atLevel p n)) hP0) k
      hprime (m := 1) (fun h ↦ hprime.not_isUnit (isUnit_of_dvd_one h))
    have hcop : IsCoprime q (primeProduct (atLevel p n)) := by
      rw [hP, show primeProduct (∅ : Finset Idl) = 1 from Finset.prod_empty]
      exact isCoprime_one_right
    simpa only [mul_one, eisensteinCoeff_one, rayWeight_depleted, ite_eq_left hcop,
      primitiveWeight_eq η hprime hqn] using heis
  · intro r hr hd
    have hmem := Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1
    have he : r = q := associated_iff_eq.mp
      (((primeSupport_prime _ hmem.1).dvd_prime_iff_associated hprime).mp hd)
    exact hmem.2 (he ▸ hq)

omit [NumberField F] in
private theorem removeRoots_one {R : Type*} [CommRing R] (S : Finset Idl)
    (hS : ∀ q ∈ S, Prime q) (β c : Idl → R) : removeRoots S β c 1 = c 1 := by
  have hf : S.filter (· ∣ (1 : Idl)) = ∅ := Finset.filter_eq_empty_iff.mpr
    fun q hq h ↦ (hS q hq).not_isUnit (isUnit_of_dvd_one h)
  rw [removeRoots, levelSum_support, hf]
  simp only [Finset.powerset_empty, Finset.sum_singleton, primeProduct, Finset.prod_empty,
    one_mul, levelShift_one]

private theorem removeRoots_prime {R : Type*} [CommRing R] (S : Finset Idl)
    (hS : ∀ q ∈ S, Prime q) {q : Idl} (hq : q ∈ S) (β c : Idl → R) :
    removeRoots S β c q = c q - β q * c 1 := by
  have hf : S.filter (· ∣ q) = {q} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hr,hd⟩
      exact associated_iff_eq.mp (((hS r hr).dvd_prime_iff_associated (hS q hq)).mp hd)
    · rintro rfl
      exact ⟨hq, dvd_refl _⟩
  rw [removeRoots, levelSum_support, hf]
  rw [show ({q} : Finset Idl).powerset = {∅,{q}} by ext t; simp [Finset.subset_singleton_iff]]
  have hsep : (∅ : Finset Idl) ∉ ({ {q} } : Finset (Finset Idl)) := by simp
  rw [Finset.sum_insert hsep, Finset.sum_singleton]
  simp only [Finset.prod_empty,
    Finset.prod_singleton, primeProduct, levelShift_one, levelShift_self c (hS q hq).ne_zero,
    one_mul, neg_mul, sub_eq_add_neg]

/-- The two coefficients used in the faithfulness argument of 8.23. Their
linear combination is exactly one, independently of the weight and x. -/
theorem comparison_prime_sub_comparison_one (p k : ℕ) (η χ : RayIdealClass F n hn →* ℂ)
    (x : ℂ) (hP : atLevel p n = ∅) (hχ : ∃ v ∈ above F p, rayWeight χ v = 1)
    {q : Idl} (hq : q ∈ above F p) :
    comparison p k η χ x q - (1 + rayWeight η q) * comparison p k η χ x 1 = 1 := by
  classical
  obtain ⟨v,hv,hvχ⟩ := hχ
  have hne : above F p ≠ (above F p).filter (fun v ↦ rayWeight χ v ≠ 1) := fun h ↦ by
    have hm := h ▸ hv
    exact (Finset.mem_filter.mp hm).2 hvχ
  have hpr : ∀ r ∈ above F p, Prime r := fun _ hr ↦ primeSupport_prime _ hr
  simp only [comparison, hP, Finset.sdiff_empty, true_and, eq_self, ite_eq_left hne,
    removeRoots_one _ hpr, removeRoots_prime _ hpr hq, modified_one, modified_prime p _ η hP hq]
  ring

/-- The other two branches of (105)/(107) have a unit coefficient at 1. -/
theorem comparison_one_of_other (p k : ℕ) (η χ : RayIdealClass F n hn →* ℂ) (x : ℂ)
    (h : ¬(atLevel p n = ∅ ∧ ∃ q ∈ above F p \ atLevel p n, rayWeight χ q = 1)) :
    comparison p k η χ x 1 = 1 := by
  let P' := above F p \ atLevel p n
  have he : ¬(atLevel p n = ∅ ∧ P' ≠ P'.filter (fun q ↦ rayWeight χ q ≠ 1)) := by
    rintro ⟨hP, hdiff⟩
    apply hdiff
    ext q
    simp only [Finset.mem_filter, iff_self_and]
    exact fun hq hv ↦ h ⟨hP, q, hq, hv⟩
  have hprime : ∀ q ∈ P'.filter (fun q ↦ rayWeight χ q ≠ 1), Prime q :=
    fun _ hq ↦ primeSupport_prime _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
  unfold comparison
  rw [ite_eq_right he, removeRoots_one _ hprime, modified_one]

/-- The source points in the Eisenstein maximal-ideal factor of §8.5. The
level of the stabilized form divides nP′. Only U at primes dividing P
is tested modulo the maximal ideal; U at the other p-primes is an
ordinary unit with its actual eigenvalue. -/
def localizedPoint [IsTotallyReal F] {K : Type*} [NormedField K] (ι : K →+* ℂ)
    (p k : ℕ) (η χ : RayIdealClass F n hn →* K) (a : Idl → K) : Prop :=
  let N := n * primeProduct (above F p \ atLevel p n)
  (∃ L : Idl, L ∣ N ∧ stabilizedPoint ι p k L
    (rayWeight (primitiveChar (ι.toMonoidHom.comp η))) a) ∧
  (∀ q : Idl, Prime q → ¬q ∣ n → q ∉ above F p → ‖a q - (1 + rayWeight χ q)‖ < 1) ∧
  (∀ q ∈ atLevel p n, ‖a q - 1‖ < 1) ∧ ∀ g, ‖η g - χ g‖ < 1

/-- The normalized point supplied to the Galois attachment has a nonzero
marked cusp form at its actual stabilized level. -/
theorem localizedPoint.exists_nonzero_form [IsTotallyReal F] {K : Type*} [NormedField K] {ι : K →+* ℂ}
    {p k : ℕ} {η χ : RayIdealClass F n hn →* K} {a : Idl → K} (h : localizedPoint ι p k η χ a) :
    ∃ L : Idl, L ∣ n * primeProduct (above F p \ atLevel p n) ∧
      ∃ Φ : Submodule (𝓞 F) (EmbSpace (realEmb F)) → EmbSpace (realEmb F) → ℂ,
        Φ ≠ 0 ∧ hasCuspCoefficients L k (rayWeight (primitiveChar (ι.toMonoidHom.comp η))) (fun m ↦ ι (a m)) Φ := by
  obtain ⟨L,hL,ha⟩ := h.1
  obtain ⟨Φ,hΦ,_⟩ := ha.2.2
  exact ⟨L,hL,Φ, form_ne_zero_of_coefficient hΦ (m := 1) one_ne_zero (by
    rw [ha.1, map_one]
    exact one_ne_zero), hΦ⟩

/-- Evaluation of the common ray group ring at all characters above χ. -/
def scalarCharacter {G O Ψ : Type*} [CommGroup G] [CommRing O]
    (emb : O →+* ℂ) (π : RayIdealClass F n hn →* G) (family : Ψ → G →* Oˣ) (i : Ψ) :
    RayIdealClass F n hn →* ℂ :=
  emb.toMonoidHom.comp (((Units.coeHom O).comp (family i)).comp π)

private theorem commonWeight {G O Ψ : Type*} [CommGroup G] [CommRing O]
    (emb : O →+* ℂ) (π : RayIdealClass F n hn →* G) (family : Ψ → G →* Oˣ) (q : Idl) :
    ∃ w : (characterEvaluation family).range, ∀ i,
      emb (w.val i) = rayWeight (scalarCharacter emb π family i) q := by
  cases hg : rayIdealClass F n hn q with
  | none =>
    exact ⟨0, fun i ↦ by simp [rayWeight, hg]⟩
  | some g =>
    let u := MonoidAlgebra.single (π g) (1 : O)
    refine ⟨⟨_, RingHom.mem_range_self (characterEvaluation family) u⟩, fun i ↦ ?_⟩
    simp [u, characterEvaluation, scalarCharacter, rayWeight, hg, MonoidAlgebra.lift_single]

/-- The scalar-action kernel test in the proof of Theorem 8.23. In case
1a subtract (1+ψ(q)) times the coefficient at 1 from the coefficient at q.
In the other two cases the coefficient at 1 suffices. The error is a member
of J in the common character ring before specialization. -/
theorem scalar_mem_of_annihilates {G O Ψ : Type*} [CommGroup G] [CommRing O]
    (emb : O →+* ℂ) (hemb : Function.Injective emb) (π : RayIdealClass F n hn →* G)
    (family : Ψ → G →* Oˣ) (χ : RayIdealClass F n hn →* ℂ) (p k : ℕ)
    (x : (characterEvaluation family).range) (c : Idl → (characterEvaluation family).range)
    (J : Ideal (characterEvaluation family).range)
    (hc : ∀ m : Idl, m ≠ 0 → ∃ b ∈ J, ∀ i,
      emb ((c m).val i) = comparison p k (scalarCharacter emb π family i) χ (emb (x.val i)) m +
        emb (b.val i))
    (y : (characterEvaluation family).range) (hy : ∀ m : Idl, m ≠ 0 → y * c m ∈ J) : y ∈ J := by
  let R := (characterEvaluation family).range
  have extR {a b : R} (h : ∀ i, emb (a.val i) = emb (b.val i)) : a = b :=
    Subtype.ext (funext fun i ↦ hemb (h i))
  obtain ⟨b₁, hb₁, h₁⟩ := hc 1 one_ne_zero
  have hy₁ : y * (c 1 - b₁) ∈ J := by
    rw [mul_sub]
    exact J.sub_mem (hy 1 one_ne_zero) (J.mul_mem_left _ hb₁)
  by_cases h : atLevel p n = ∅ ∧ ∃ q ∈ above F p \ atLevel p n, rayWeight χ q = 1
  · obtain ⟨hP, q, hq', hχ⟩ := h
    have hq := (Finset.mem_sdiff.mp hq').1
    have hq0 := (primeSupport_prime _ hq).ne_zero
    obtain ⟨bq, hbq, hqv⟩ := hc q hq0
    obtain ⟨w, hw⟩ := commonWeight emb π family q
    have he : c q - bq - (1 + w) * (c 1 - b₁) = 1 := by
      apply extR
      intro i
      change emb ((c q).val i - bq.val i - (1 + w.val i) * ((c 1).val i - b₁.val i)) = emb 1
      simp only [map_sub, map_mul, map_add, map_one, hqv i, h₁ i, add_sub_cancel_right, hw i]
      exact comparison_prime_sub_comparison_one _ _ _ _ _ hP ⟨q,hq,hχ⟩ hq
    have hqJ : y * (c q - bq) ∈ J := by
      rw [mul_sub]
      exact J.sub_mem (hy q hq0) (J.mul_mem_left _ hbq)
    have H := J.sub_mem hqJ (J.mul_mem_left (1+w) hy₁)
    have rearrange : (1+w) * (y * (c 1 - b₁)) = y * ((1+w) * (c 1-b₁)) := by ring
    rwa [rearrange, ← mul_sub, he, mul_one] at H
  · have he : c 1 - b₁ = 1 := by
      apply extR
      intro i
      change emb ((c 1).val i - b₁.val i) = emb 1
      rw [map_sub, h₁, add_sub_cancel_right, map_one, comparison_one_of_other _ _ _ _ _ h]
    simpa only [he, mul_one] using hy₁

/-- In the nontrivial case of Remark 5.8 the common cusp coefficient
vector survives reduction modulo the congruence ideal. -/
theorem exists_coefficient_outside_of_congruence {G O Ψ : Type*} [CommGroup G] [CommRing O]
    (emb : O →+* ℂ) (hemb : Function.Injective emb) (π : RayIdealClass F n hn →* G)
    (family : Ψ → G →* Oˣ) (χ : RayIdealClass F n hn →* ℂ) (p k : ℕ)
    (x : (characterEvaluation family).range) (c : Idl → (characterEvaluation family).range)
    (J : Ideal (characterEvaluation family).range) (hJ : J ≠ ⊤)
    (hc : ∀ m : Idl, m ≠ 0 → ∃ b ∈ J, ∀ i,
      emb ((c m).val i) = comparison p k (scalarCharacter emb π family i) χ (emb (x.val i)) m +
        emb (b.val i)) : ∃ m : Idl, m ≠ 0 ∧ c m ∉ J := by
  by_contra! h
  exact hJ ((Ideal.eq_top_iff_one _).mpr (scalar_mem_of_annihilates emb hemb π family χ p k x c J hc 1
    (fun m hm ↦ by simpa using h m hm)))

/-- A polynomial in the integral U operator on the standard-chart coefficient
system. Iterating U_q reads the coefficient at q^j m. -/
def polynomialUCoeff {O A : Type*} [CommRing O] [CommRing A] (φ : O →+* A)
    (P : Polynomial O) (q : Idl) (a : Idl → A) (m : Idl) : A :=
  ∑ j ∈ P.support, φ (P.coeff j) * a (q^j*m)

omit [NumberField F] in
/-- A single projector polynomial over the coefficient ring preserves the
simultaneous DK congruence. The same element of the character image supplies
the error for all readings, even when individual characters coincide modulo p. -/
theorem polynomialU_common_congruence {G O Ψ : Type*} [CommGroup G] [CommRing O]
    (family : Ψ → G →* Oˣ) (emb : O →+* ℂ) (P : Polynomial O) {q : Idl} (hq : q ≠ 0)
    (t : (characterEvaluation family).range) (c : Idl → (characterEvaluation family).range)
    (a : Ψ → Idl → ℂ)
    (hc : ∀ m : Idl, m ≠ 0 → ∃ b : (characterEvaluation family).range, ∀ i,
      emb ((c m).val i) = a i m + emb ((t*b).val i)) :
    ∃ c' : Idl → (characterEvaluation family).range,
      (∀ m i, emb ((c' m).val i) =
        polynomialUCoeff emb P q (fun l ↦ emb ((c l).val i)) m) ∧
      ∀ m : Idl, m ≠ 0 → ∃ b' : (characterEvaluation family).range, ∀ i,
        emb ((c' m).val i) = polynomialUCoeff emb P q (a i) m + emb ((t*b').val i) := by
  let R := (characterEvaluation family).range
  let incl : O →+* R := (characterEvaluation family).rangeRestrict.comp (algebraMap O (MonoidAlgebra O G))
  let ev (i : Ψ) := emb.comp ((Pi.evalRingHom _ i).comp R.subtype)
  have hi (i : Ψ) (z : O) : ev i (incl z) = emb z := by
    apply congrArg emb
    change MonoidAlgebra.lift O O G _ (algebraMap O (MonoidAlgebra O G) z) = z
    exact (MonoidAlgebra.lift O O G _).commutes z
  have hmap (c₀ : Idl → R) (m : Idl) (i : Ψ) :
      ev i (polynomialUCoeff incl P q c₀ m) = polynomialUCoeff emb P q (fun l ↦ ev i (c₀ l)) m := by
    simp only [polynomialUCoeff, map_sum, map_mul, hi]
  refine ⟨polynomialUCoeff incl P q c, hmap c, fun m hm ↦ ?_⟩
  choose b hb using fun j : ℕ ↦ hc (q^j*m) (mul_ne_zero (pow_ne_zero _ hq) hm)
  refine ⟨∑ j ∈ P.support, incl (P.coeff j) * b j, fun i ↦ ?_⟩
  change ev i (polynomialUCoeff incl P q c m) = _ + ev i (t * _)
  rw [hmap, map_mul, map_sum, Finset.mul_sum, polynomialUCoeff, polynomialUCoeff, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,hi,show ev i (c (q^j*m)) = a i (q^j*m) + ev i (t * b j) from hb j i,map_mul]
  ring

/-- Fixed-weight T2 target for the DK arithmetic inputs. O contains the
character values, K is the p-adic splitting field (or its algebraic closure),
ι is its complex embedding, χ is the prime-to-p character lifted to G,
and Ψ indexes the trivial-zero-free extensions of χ. The existential
coefficients θ and x are pinned by their analytic specializations. Remark
5.8 reduces the source to nonunit θ. The selected T3 point occurs with
nonzero total coefficient in the expansion of this very specialization. -/
def ordinaryCuspidalCongruence [IsTotallyReal F]
    {O K G Ψ : Type*} [CommRing O] [NormedField K] [CommGroup G] [Fintype Ψ]
    (inc : O →+* K) (ι : K →+* ℂ) (π : RayIdealClass F n hn →* G)
    (χ : G →* Oˣ) (family : Ψ → G →* Oˣ) (p k : ℕ) : Prop :=
  let R := (characterEvaluation family).range
  let emb := ι.comp inc
  let char (χ' : G →* Oˣ) := emb.toMonoidHom.comp (((Units.coeHom O).comp χ').comp π)
  let P := atLevel p n
  let P' := above F p \ P
  let firstCase := P = ∅ ∧ ∃ q ∈ P', rayWeight (char χ) q = 1
  ∃ (θ x : R) (c : Idl → R),
    θ ∈ nonZeroDivisors R ∧ x ∈ nonZeroDivisors R ∧ (¬firstCase → x = 1) ∧
    (∀ i, emb (θ.val i) = thetaValue p (char (family i)) ∧
      (firstCase → emb (x.val i) = ratioValue k (char (family i)))) ∧
    (∀ i, ordinaryExpansion ι p k (n * primeProduct P') (rayWeight (primitiveChar (char (family i))))
      (fun m ↦ inc ((c m).val i))) ∧
    (¬IsUnit θ ∧ ∃ (i : Ψ) (a : Idl → K),
      supportsPoint ι p k (n * primeProduct P') (rayWeight (primitiveChar (char (family i))))
        (fun m ↦ inc ((c m).val i)) a ∧
      localizedPoint ι p k (inc.toMonoidHom.comp (((Units.coeHom O).comp (family i)).comp π))
        (inc.toMonoidHom.comp (((Units.coeHom O).comp χ).comp π)) a) ∧
    ∀ m : Idl, m ≠ 0 → ∃ b : R, ∀ i,
      emb ((c m).val i) = comparison p k (char (family i)) (char χ) (emb (x.val i)) m +
        emb ((x * θ * b).val i)

/-- The T3 point obtained from the fixed-weight target. Its eigensystem is
supported on the oldform expansion of the very same specialization with
the group-ring coefficients supplied here. -/
theorem ordinaryCuspidalCongruence.exists_supported_localizedPoint [IsTotallyReal F]
    {O K G Ψ : Type*} [CommRing O] [NormedField K] [CommGroup G] [Fintype Ψ]
    {inc : O →+* K} {ι : K →+* ℂ} {π : RayIdealClass F n hn →* G}
    {χ : G →* Oˣ} {family : Ψ → G →* Oˣ} {p k : ℕ}
    (hinc : Function.Injective inc) (h : ordinaryCuspidalCongruence inc ι π χ family p k) :
    let R := (characterEvaluation family).range
    let emb := ι.comp inc
    let χ₀ := emb.toMonoidHom.comp (((Units.coeHom O).comp χ).comp π)
    ∃ (θ x : R) (c : Idl → R) (i : Ψ) (a : Idl → K),
      (∀ v, emb (θ.val v) = thetaValue p (scalarCharacter emb π family v)) ∧
      (∀ m : Idl, m ≠ 0 → ∃ b : R, ∀ v,
        emb ((c m).val v) = comparison p k (scalarCharacter emb π family v) χ₀ (emb (x.val v)) m +
          emb ((x * θ * b).val v)) ∧
      (∃ m : Idl, m ≠ 0 ∧ c m ∉ Ideal.span ({x * θ} : Set R)) ∧
      ordinaryExpansion ι p k (n * primeProduct (above F p \ atLevel p n))
        (rayWeight (primitiveChar (scalarCharacter emb π family i))) (fun m ↦ inc ((c m).val i)) ∧
      supportsPoint ι p k (n * primeProduct (above F p \ atLevel p n))
        (rayWeight (primitiveChar (scalarCharacter emb π family i))) (fun m ↦ inc ((c m).val i)) a ∧
      localizedPoint ι p k (inc.toMonoidHom.comp (((Units.coeHom O).comp (family i)).comp π))
        (inc.toMonoidHom.comp (((Units.coeHom O).comp χ).comp π)) a := by
  intro R emb χ₀
  obtain ⟨θ, x, c, _, _, _, hv, hforms, ⟨hθ, i, a, hs, hp⟩, hc⟩ := h
  refine ⟨θ, x, c, i, a, fun v ↦ (hv v).1, hc, ?_, hforms i, hs, hp⟩
  let J := Ideal.span ({x * θ} : Set R)
  have hJ : J ≠ ⊤ := fun htop ↦ hθ (isUnit_of_mul_isUnit_right (Ideal.span_singleton_eq_top.mp htop))
  apply exists_coefficient_outside_of_congruence emb (ι.injective.comp hinc) π family χ₀ p k x c J hJ
  intro m hm
  obtain ⟨b,hb⟩ := hc m hm
  exact ⟨x * θ * b, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), hb⟩

/-- The high-weight quantifier in Corollaries 8.19 and 8.21. Coefficients
of the ordinary points may be taken in the p-adic algebraic closure K. -/
def cofinalOrdinaryCuspidalCongruence [IsTotallyReal F]
    {O K G Ψ : Type*} [CommRing O] [NormedField K] [CommGroup G] [Fintype Ψ]
    (inc : O →+* K) (ι : K →+* ℂ) (π : RayIdealClass F n hn →* G)
    (χ : G →* Oˣ) (family : Ψ → G →* Oˣ) (p : ℕ) : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k : ℕ, 2 < k → k ≡ 1 [MOD (p-1) * p^N] →
    ordinaryCuspidalCongruence inc ι π χ family p k

end New.BrumerStark.OrdinaryFamily
