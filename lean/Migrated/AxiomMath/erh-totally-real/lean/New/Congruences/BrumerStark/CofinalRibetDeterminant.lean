import New.Congruences.BrumerStark.LocalizedRibetDeterminant
import New.Congruences.BrumerStark.RibetSignedCharacterOrder

/-! # The cofinal ordinary congruence and the integral index of one layer matrix -/

namespace ERH.DKRibet

open New NumberField New.BrumerStark New.BrumerStark.OrdinaryFamily
open DedekindZetaZeroFree.AbelianQuotient

variable {F B R : Type} [Field F] [NumberField F] [IsTotallyReal F] [Algebra F Ω]
  {p : ℕ} [Fact p.Prime] [CommRing B] [CommRing R] {s : ℕ}

/-- Read a finite-order character on the narrow ray quotient in the p-adic field. -/
def coefficientCharacter {O G C K : Type} [CommRing O] [Group G] [Group C] [Field K]
    (inc : O →+* K) (π : C →* G) (η : G →* Oˣ) : C →* K :=
  inc.toMonoidHom.comp (((Units.coeHom O).comp η).comp π)

/-- The integral coefficients, normalization and ordinary expansions in a single
T2 witness. The comparison at every ideal holds in the same character order. -/
structure RibetCuspSpecialization {O G Ψ : Type} [CommRing O] [CommGroup G] [Fintype Ψ]
    (inc : O →+* PadicAlgCl p) (ι : PadicAlgCl p →+* ℂ)
    {level : Ideal (𝓞 F)} {hn : level ≠ 0} (π : RayIdealClass F level hn →* G)
    (χ : G →* Oˣ) (family : Ψ → G →* Oˣ) (k : ℕ) (t x : (characterEvaluation family).range)
    (c : Ideal (𝓞 F) → (characterEvaluation family).range) : Prop where
  regular_theta : t ∈ nonZeroDivisors _
  regular_x : x ∈ nonZeroDivisors _
  normalized : (¬ (atLevel p level = ∅ ∧ ∃ q ∈ above F p \ atLevel p level,
    rayWeight (ι.toMonoidHom.comp (coefficientCharacter inc π χ)) q = 1)) → x = 1
  expansion : ∀ j, ordinaryExpansion ι p k (level * primeProduct (above F p \ atLevel p level))
    (rayWeight (primitiveChar (scalarCharacter (ι.comp inc) π family j))) (fun m ↦ inc ((c m).val j))
  congruence : ∀ m : Ideal (𝓞 F), m ≠ 0 → ∃ b : (characterEvaluation family).range, ∀ i,
    ι (inc ((c m).val i)) = comparison p k (scalarCharacter (ι.comp inc) π family i)
      (ι.toMonoidHom.comp (coefficientCharacter inc π χ)) (ι (inc (x.val i))) m +
      ι (inc ((x * t * b).val i))

omit [IsTotallyReal F] [Algebra F Ω] in
/-- At a level containing all the ordinary primes, the multiplier in the T2
expansion is one. Its first coefficient reduces to one in the same principal
quotient in which the Hecke operators must act. -/
theorem RibetCuspSpecialization.normalization_of_allAtLevel {O G Ψ : Type}
    [CommRing O] [CommGroup G] [Fintype Ψ] {inc : O →+* PadicAlgCl p} {ι : PadicAlgCl p →+* ℂ}
    {level : Ideal (𝓞 F)} {hn : level ≠ 0} {π : RayIdealClass F level hn →* G}
    {χ : G →* Oˣ} {family : Ψ → G →* Oˣ} {k : ℕ} {t x : (characterEvaluation family).range}
    {c : Ideal (𝓞 F) → (characterEvaluation family).range}
    (h : RibetCuspSpecialization inc ι π χ family k t x c) (hi : Function.Injective inc)
    (allAt : atLevel p level = above F p) :
    x = 1 ∧ ∃ z, c 1 = 1 + t * z := by
  have other : ¬ (atLevel p level = ∅ ∧ ∃ q ∈ above F p \ atLevel p level,
      rayWeight (ι.toMonoidHom.comp (coefficientCharacter inc π χ)) q = 1) := by simp [allAt]
  obtain rfl := h.normalized other
  obtain ⟨z,hz⟩ := h.congruence 1 one_ne_zero
  refine ⟨rfl, z, Subtype.ext (funext fun j ↦ hi (ι.injective ?_))⟩
  have e := hz j
  rw [comparison_one_of_other _ _ _ _ _ other] at e
  simpa using e

/-- The localized Hecke algebra, ray map and column comparison required on
the normalized systems actually occurring in the ordinary cusp expansion. -/
def RibetHeckeComparisonWith {O G Ψ : Type} [CommRing O] [CommGroup G] [Fintype Ψ]
    (inc : O →+* PadicAlgCl p) (ι : PadicAlgCl p →+* ℂ)
    {level : Ideal (𝓞 F)} {hn : level ≠ 0} (π : RayIdealClass F level hn →* G)
    (χ : G →* Oˣ) (family : Ψ → G →* Oˣ) (d : ℕ) (proj : B →+* R)
    (θ : B)
    (scalar : (characterEvaluation family).range →+* R)
    (test : ℕ → Ψ → (Ideal (𝓞 F) → PadicAlgCl p) → Prop) : Prop :=
  ∀ k, 2 < k → (p^d).totient ∣ k - 1 → ordinaryCuspidalCongruence inc ι π χ family p k →
      ∀ t : (characterEvaluation family).range, scalar t = proj θ →
      ∀ (x : (characterEvaluation family).range) (c : Ideal (𝓞 F) → (characterEvaluation family).range),
      RibetCuspSpecialization inc ι π χ family k t x c →
      ∀ (j : Ψ) (a : Ideal (𝓞 F) → PadicAlgCl p),
        supportsPoint ι p k (level * primeProduct (above F p \ atLevel p level))
          (rayWeight (primitiveChar (scalarCharacter (ι.comp inc) π family j)))
          (fun m ↦ inc ((c m).val j)) a →
        localizedPoint ι p k (coefficientCharacter inc π (family j)) (coefficientCharacter inc π χ) a →
      test k j a

/-- At full depletion the actual oldforms already have the base level.
Their common integral coefficients reduce to a normalized vector modulo the
projected theta. The Hecke calculation only has to act on these expansions. -/
def RibetHeckeComparisonAtLevel {O G Ψ : Type} [CommRing O] [CommGroup G] [Fintype Ψ]
    (inc : O →+* PadicAlgCl p) (ι : PadicAlgCl p →+* ℂ)
    {level : Ideal (𝓞 F)} {hn : level ≠ 0} (π : RayIdealClass F level hn →* G)
    (χ : G →* Oˣ) (family : Ψ → G →* Oˣ) (d : ℕ) (proj : B →+* R) (θ : B)
    (scalar : (characterEvaluation family).range →+* R)
    (test : ℕ → Ψ → (Ideal (𝓞 F) → PadicAlgCl p) → Prop) : Prop :=
  ∀ k, 2 < k → (p^d).totient ∣ k - 1 → ∀ t, scalar t = proj θ →
    ∀ c : Ideal (𝓞 F) → (characterEvaluation family).range,
      RibetCuspSpecialization inc ι π χ family k t 1 c →
      Ideal.Quotient.mk (Ideal.span {proj θ}) (scalar (c 1)) = 1 →
      ∀ j a, supportsPoint ι p k level (rayWeight (primitiveChar (scalarCharacter (ι.comp inc) π family j)))
        (fun m ↦ inc ((c m).val j)) a →
        localizedPoint ι p k (coefficientCharacter inc π (family j)) (coefficientCharacter inc π χ) a →
        test k j a

omit [Algebra F Ω] in
theorem RibetHeckeComparisonAtLevel.toComparison {O G Ψ : Type} [CommRing O] [CommGroup G] [Fintype Ψ]
    {inc : O →+* PadicAlgCl p} {ι : PadicAlgCl p →+* ℂ}
    {level : Ideal (𝓞 F)} {hn : level ≠ 0} {π : RayIdealClass F level hn →* G}
    {χ : G →* Oˣ} {family : Ψ → G →* Oˣ} {d : ℕ} {proj : B →+* R} {θ : B}
    {scalar : (characterEvaluation family).range →+* R}
    {test : ℕ → Ψ → (Ideal (𝓞 F) → PadicAlgCl p) → Prop}
    (h : RibetHeckeComparisonAtLevel inc ι π χ family d proj θ scalar test)
    (hi : Function.Injective inc) (allAt : atLevel p level = above F p) :
    RibetHeckeComparisonWith inc ι π χ family d proj θ scalar test := by
  intro k hk hw _ t ht x c spec j a support pt
  obtain ⟨rfl,z,h1⟩ := spec.normalization_of_allAtLevel hi allAt
  refine h k hk hw t ht c spec ?_ j a ?_ pt
  · have hz : Ideal.Quotient.mk (Ideal.span {proj θ}) (proj θ) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [h1, map_add, map_one, map_mul, ht, map_add, map_one, map_mul, hz, zero_mul, add_zero]
  · simpa [allAt, primeProduct] using support

/-- The usual fixed-weight determinant test on the projected matrix. -/
def RibetHeckeComparison {O G Ψ : Type} [CommRing O] [CommGroup G] [Fintype Ψ]
    (inc : O →+* PadicAlgCl p) (ι : PadicAlgCl p →+* ℂ)
    {level : Ideal (𝓞 F)} {hn : level ≠ 0} (π : RayIdealClass F level hn →* G)
    (χ : G →* Oˣ) (family : Ψ → G →* Oˣ) (d : ℕ) (proj : B →+* R)
    (matrix : Matrix (Fin s) (Fin s) B) (θ : B)
    (scalar : (characterEvaluation family).range →+* R) : Prop :=
  RibetHeckeComparisonWith inc ι π χ family d proj θ scalar fun k j a ↦
    OrdinaryRibetTest F p k d level hn ι (coefficientCharacter inc π χ)
      (Set.range fun i ↦ coefficientCharacter inc π (family i)) (coefficientCharacter inc π (family j), a) proj matrix θ

omit [Algebra F Ω] in
/-- Replace the test on each actual supported point by a consequence. -/
theorem RibetHeckeComparisonWith.mono {O G Ψ : Type} [CommRing O] [CommGroup G] [Fintype Ψ]
    {inc : O →+* PadicAlgCl p} {ι : PadicAlgCl p →+* ℂ}
    {level : Ideal (𝓞 F)} {hn : level ≠ 0} {π : RayIdealClass F level hn →* G}
    {χ : G →* Oˣ} {family : Ψ → G →* Oˣ} {d : ℕ} {proj : B →+* R} {θ : B}
    {scalar : (characterEvaluation family).range →+* R}
    {U V : ℕ → Ψ → (Ideal (𝓞 F) → PadicAlgCl p) → Prop}
    (h : RibetHeckeComparisonWith inc ι π χ family d proj θ scalar U)
    (implies : ∀ k, (p^d).totient ∣ k - 1 → ∀ j a, U k j a → V k j a) :
    RibetHeckeComparisonWith inc ι π χ family d proj θ scalar V := by
  intro k hk hw hc t ht x c hcommon j a hs hpoint
  exact implies k hw j a (h k hk hw hc t ht x c hcommon j a hs hpoint)

/-- T2 and the remaining Hecke-algebra and arithmetic comparisons at usable weights.
The scalar tested in §9 has the analytic readings of the very family in the congruence.
The allowed Hecke coordinates are labeled by those same characters. -/
inductive CofinalRibetTest (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [Algebra F Ω]
    (p : ℕ) [Fact p.Prime] (proj : B →+* R) (matrix : Matrix (Fin s) (Fin s) B) (θ : B) : Type 1 where
  | unit (h : IsUnit (proj θ))
  | cuspidal {O G Ψ : Type} [CommRing O] [CommGroup G] [Fintype Ψ]
    (level : Ideal (𝓞 F)) (hn : level ≠ 0) (inc : O →+* PadicAlgCl p)
    (ι : PadicAlgCl p →+* ℂ) (π : RayIdealClass F level hn →* G)
    (χ : G →* Oˣ) (family : Ψ → G →* Oˣ) (d : ℕ)
    (eval : R →+* (Ψ → PadicAlgCl p)) (separates : Function.Injective eval)
    (scalar : (characterEvaluation family).range →+* R)
    (specializes : ∀ t i, eval (scalar t) i = inc (t.val i))
    (values : ∀ i, ι (eval (proj θ) i) = thetaValue p
      (ι.toMonoidHom.comp (coefficientCharacter inc π (family i))))
    (hecke : RibetHeckeComparison inc ι π χ family d proj matrix θ scalar)

/-- On a signed pullback of a supported roster, the coefficient ring and
the character evaluation are prescribed by the family. Construct the scalar
map internally, with a separate unit branch requiring no cuspidal input. -/
noncomputable def CofinalRibetTest.of_twisted {O A G Ψ : Type}
    [CommRing O] [CommGroup A] [CommGroup G] [Fintype Ψ]
    (inc : O →+* PadicAlgCl p) (hi : Function.Injective inc) (ι : PadicAlgCl p →+* ℂ)
    {level : Ideal (𝓞 F)} {hn : level ≠ 0} (π : RayIdealClass F level hn →* A)
    (q : A →* G) (onto : Function.Surjective q) (u χ : A →* Oˣ) (family : Ψ → G →* Oˣ)
    (proj : B →+* (characterEvaluation family).range) (matrix : Matrix (Fin s) (Fin s) B) (θ : B)
    (values : ∀ i, ι (inc ((proj θ).val i)) =
      thetaValue p (ι.toMonoidHom.comp (coefficientCharacter inc π (twistedFamily q u family i))))
    (hecke : ¬IsUnit (proj θ) → ∃ d, RibetHeckeComparison inc ι π χ (twistedFamily q u family) d
      proj matrix θ (twistedFamilyScalar q u family onto)) : CofinalRibetTest F p proj matrix θ := by
  classical
  by_cases h : IsUnit (proj θ)
  · exact .unit h
  · exact .cuspidal level hn inc ι π χ (twistedFamily q u family) (hecke h).choose
      (RingHom.pi fun i ↦ inc.comp ((Pi.evalRingHom _ i).comp (characterEvaluation family).range.subtype))
      (fun _ _ eq ↦ Subtype.ext (funext fun i ↦ hi (congrFun eq i)))
      (twistedFamilyScalar q u family onto) (fun _ _ ↦ rfl) values (hecke h).choose_spec

/-- T2 is required on the selected conductor and roster, only on the cuspidal
branch. This lets its owner supply a theorem for the physical layers. -/
def CofinalRibetTest.CuspCongruence {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : CofinalRibetTest F p proj matrix θ) : Prop := by
  cases test with
  | unit => exact True
  | cuspidal level hn inc ι π χ family =>
    exact ¬IsUnit (proj θ) → cofinalOrdinaryCuspidalCongruence inc ι π χ family p

/-- The T2 input to the signed pullback is precisely its actual cofinal cusp
congruence on the nonunit branch. -/
theorem CofinalRibetTest.of_twisted_cusp {O A G Ψ : Type}
    [CommRing O] [CommGroup A] [CommGroup G] [Fintype Ψ]
    (inc : O →+* PadicAlgCl p) (hi : Function.Injective inc) (ι : PadicAlgCl p →+* ℂ)
    {level : Ideal (𝓞 F)} {hn : level ≠ 0} (π : RayIdealClass F level hn →* A)
    (q : A →* G) (onto : Function.Surjective q) (u χ : A →* Oˣ) (family : Ψ → G →* Oˣ)
    (proj : B →+* (characterEvaluation family).range) (matrix : Matrix (Fin s) (Fin s) B) (θ : B)
    (values : ∀ i, ι (inc ((proj θ).val i)) =
      thetaValue p (ι.toMonoidHom.comp (coefficientCharacter inc π (twistedFamily q u family i))))
    (hecke : ¬IsUnit (proj θ) → ∃ d, RibetHeckeComparison inc ι π χ (twistedFamily q u family) d
      proj matrix θ (twistedFamilyScalar q u family onto)) :
    (of_twisted inc hi ι π q onto u χ family proj matrix θ values hecke).CuspCongruence ↔
      (¬IsUnit (proj θ) → cofinalOrdinaryCuspidalCongruence inc ι π χ (twistedFamily q u family) p) := by
  classical
  unfold of_twisted
  split_ifs with h
  · change True ↔ _
    simp [h]
  · rfl

/-- One specialization at the exponent stored by this component's Hecke comparison. -/
def CofinalRibetTest.CuspAtWeight {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : CofinalRibetTest F p proj matrix θ) (accept : ℕ → Prop) : Prop := by
  cases test with
  | unit => exact True
  | cuspidal level hn inc ι π χ family d =>
    exact ¬IsUnit (proj θ) → ∃ k, accept k ∧ (p^d).totient ∣ k - 1 ∧
      ordinaryCuspidalCongruence inc ι π χ family p k

abbrev CofinalRibetTest.CuspAtPrecision {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : CofinalRibetTest F p proj matrix θ) (bound : ℕ := 2) : Prop :=
  test.CuspAtWeight (bound < ·)

theorem CofinalRibetTest.cuspAtPrecision_of_cofinal {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : CofinalRibetTest F p proj matrix θ) (h : test.CuspCongruence) (bound : ℕ := 2) :
    test.CuspAtPrecision (max 2 bound) := by
  cases test with
  | unit => trivial
  | cuspidal level hn inc ι π χ family d =>
    exact fun hu ↦ exists_weight_for_ribet_above inc ι π χ family (h hu) d bound

/-- The signed pullback needs a specialization at its chosen nonunit Hecke exponent. -/
theorem CofinalRibetTest.of_twisted_precision {O A G Ψ : Type}
    [CommRing O] [CommGroup A] [CommGroup G] [Fintype Ψ]
    (inc : O →+* PadicAlgCl p) (hi : Function.Injective inc) (ι : PadicAlgCl p →+* ℂ)
    {level : Ideal (𝓞 F)} {hn : level ≠ 0} (π : RayIdealClass F level hn →* A)
    (q : A →* G) (onto : Function.Surjective q) (u χ : A →* Oˣ) (family : Ψ → G →* Oˣ)
    (proj : B →+* (characterEvaluation family).range) (matrix : Matrix (Fin s) (Fin s) B) (θ : B)
    (values : ∀ i, ι (inc ((proj θ).val i)) =
      thetaValue p (ι.toMonoidHom.comp (coefficientCharacter inc π (twistedFamily q u family i))))
    (hecke : ¬IsUnit (proj θ) → ∃ d, RibetHeckeComparison inc ι π χ (twistedFamily q u family) d
      proj matrix θ (twistedFamilyScalar q u family onto))
    (weights : ∀ hu : ¬IsUnit (proj θ), ∃ k, 2 < k ∧ (p^(hecke hu).choose).totient ∣ k - 1 ∧
      ordinaryCuspidalCongruence inc ι π χ (twistedFamily q u family) p k) :
    (of_twisted inc hi ι π q onto u χ family proj matrix θ values hecke).CuspAtPrecision := by
  classical
  unfold of_twisted
  split_ifs with h
  · trivial
  · exact fun hu ↦ weights hu

/-- Only the cuspidal branch needs attachments, at its own character and residual. -/
def CofinalRibetTest.FamilySource {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : CofinalRibetTest F p proj matrix θ) (accept : ℕ → Prop) : Prop := by
  cases test with
  | unit => exact True
  | cuspidal level hn inc ι π χ family =>
    exact ¬IsUnit (proj θ) → ∀ {k}, accept k → 2 < k ∧
      ∀ j, LocalizedAttachmentFor ι k (coefficientCharacter inc π (family j)) (coefficientCharacter inc π χ)

/-- Apply the ordinary attachment at the chosen precision of the same determinant test. -/
theorem CofinalRibetTest.det_mem_of_family {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : CofinalRibetTest F p proj matrix θ) {accept : ℕ → Prop}
    (cusp : test.CuspAtWeight accept)
    (source : test.FamilySource accept) :
    proj matrix.det ∈ Ideal.span {proj θ} := by
  cases test with
  | unit h => rw [Ideal.span_singleton_eq_top.mpr h]; exact Submodule.mem_top
  | cuspidal level hn inc ι π χ family d eval separates scalar specializes values hecke =>
    by_cases hu : IsUnit (proj θ)
    · rw [Ideal.span_singleton_eq_top.mpr hu]
      exact Submodule.mem_top
    obtain ⟨k,hbound,hprec,hc⟩ := cusp hu
    obtain ⟨hk,atWeight⟩ := source hu hbound
    have hfixed := hc
    obtain ⟨t,x,c,ht,hx,hnorm,hvals,hexp,⟨_,j,a,hsupport,hpoint⟩,hcommon⟩ := hc
    have heq : scalar t = proj θ := separates (funext fun i ↦ by
      rw [specializes]
      exact ι.injective ((hvals i).1.trans (values i).symm))
    apply (hecke k hk hprec hfixed t heq x c ⟨ht,hx,hnorm,hexp,hcommon⟩ j a hsupport hpoint).det_mem_of_family hk hprec
    rintro η ⟨i,rfl⟩
    exact atWeight i

/-- Specialize a uniform weight source on the characters present in the chosen test. -/
theorem CofinalRibetTest.det_mem_of_weight_on {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : CofinalRibetTest F p proj matrix θ) {accept : ℕ → Prop}
    (cusp : test.CuspAtWeight accept)
    (source : ∀ {k}, accept k → 2 < k ∧ LocalizedAttachmentAtWeight F p k) :
    proj matrix.det ∈ Ideal.span {proj θ} := by
  apply test.det_mem_of_family cusp
  cases test with
  | unit => trivial
  | cuspidal level hn inc ι π χ family =>
    intro _ k h
    refine ⟨(source h).1,?_⟩
    intro j a pt
    exact (source h).2 pt

/-- Cofinality gives a weight in the range of the ordinary attachment of this fibre. -/
theorem CofinalRibetTest.cuspAtOddWeight {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : CofinalRibetTest F p proj matrix θ) (cusp : test.CuspCongruence) (bound : ℕ) :
    test.CuspAtWeight (fun k ↦ max 2 bound < k ∧ Odd k) := by
  cases test with
  | unit => trivial
  | cuspidal level hn inc ι π χ family d =>
    exact fun hu ↦ exists_odd_weight_for_ribet_above inc ι π χ family (cusp hu) d bound

/-- Pick an odd weight above the attachment bound from the cofinal cusp. -/
theorem CofinalRibetTest.det_mem_of_weight_above {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : CofinalRibetTest F p proj matrix θ) {bound : ℕ}
    (cusp : test.CuspCongruence) (source : LocalizedAttachmentAbove F p bound) :
    proj matrix.det ∈ Ideal.span {proj θ} :=
  test.det_mem_of_weight_on (test.cuspAtOddWeight cusp bound) fun h ↦
    ⟨(max_lt_iff.mp h.1).1, source (max_lt_iff.mp h.1).2 (max_lt_iff.mp h.1).1 h.2⟩

/-- Use an all-weight source at one admissible weight of each nonunit test. -/
theorem CofinalRibetTest.det_mem_of_weight {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : CofinalRibetTest F p proj matrix θ) (cusp : test.CuspAtPrecision)
    (source : LocalizedAttachmentInput F p) :
    proj matrix.det ∈ Ideal.span {proj θ} :=
  test.det_mem_of_weight_on (accept := (2 < ·)) cusp fun hk ↦ ⟨hk,fun pt ↦ source hk pt⟩

/-- Apply the ordinary Galois and Ribet theorems at a sufficiently deep T2 weight. -/
theorem CofinalRibetTest.det_mem_of_attachment {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : CofinalRibetTest F p proj matrix θ) (cusp : test.CuspCongruence)
    (source : LocalizedAttachmentInput F p) :
    proj matrix.det ∈ Ideal.span {proj θ} :=
  test.det_mem_of_weight (test.cuspAtPrecision_of_cofinal cusp) source

/-- Cofinal tests on the integral factors of the chosen character order. Each
nonunit factor uses its own residual character and cofinal cusp. -/
inductive ComponentRibetTests (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [Algebra F Ω]
    (p : ℕ) [Fact p.Prime] (proj : B →+* R) (matrix : Matrix (Fin s) (Fin s) B) (θ : B) : Type 1 where
  | single (test : CofinalRibetTest F p proj matrix θ)
  | product {J : Type} {A : J → Type} [∀ j, CommRing (A j)] (e : R ≃+* ∀ j, A j)
      (test : ∀ j, CofinalRibetTest F p (((Pi.evalRingHom A j).comp e.toRingHom).comp proj) matrix θ)

instance {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B} :
    Coe (CofinalRibetTest F p proj matrix θ) (ComponentRibetTests F p proj matrix θ) :=
  ⟨ComponentRibetTests.single⟩

/-- Take the common character order with the supported roster and partition it
using its integral tame Fourier projections. -/
noncomputable def ComponentRibetTests.of_tame {G O X : Type} [CommGroup G] [CommRing O] [IsDomain O] [Finite X]
    (H : Subgroup G) [Fintype H] (family : X → G →* Oˣ) (hcard : IsUnit (Fintype.card H : O))
    (proj : B →+* (characterEvaluation family).range) (matrix : Matrix (Fin s) (Fin s) B) (θ : B)
    (test : ∀ c, CofinalRibetTest F p ((restrictTame H family c).comp proj) matrix θ) :
    ComponentRibetTests F p proj matrix θ :=
  .product (tameCharacterEquiv H family hcard) test

def ComponentRibetTests.CuspCongruence {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (tests : ComponentRibetTests F p proj matrix θ) : Prop := by
  cases tests with
  | single test => exact test.CuspCongruence
  | product e test => exact ∀ j, (test j).CuspCongruence

def ComponentRibetTests.CuspAtPrecision {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (tests : ComponentRibetTests F p proj matrix θ) (bound : ℕ := 2) : Prop := by
  cases tests with
  | single test => exact test.CuspAtPrecision bound
  | product e test => exact ∀ j, (test j).CuspAtPrecision bound

private theorem mem_span_of_product {R : Type} [CommRing R] {J : Type} {A : J → Type}
    [∀ j, CommRing (A j)] (e : R ≃+* ∀ j, A j) (x y : R)
    (factors : ∀ j, (e x) j ∈ Ideal.span {(e y) j}) : x ∈ Ideal.span {y} := by
  choose w hw using fun j ↦ Ideal.mem_span_singleton.mp (factors j)
  refine Ideal.mem_span_singleton.mpr ⟨e.symm w, e.injective ?_⟩
  rw [map_mul, e.apply_symm_apply]
  exact funext hw

/-- The ordinary source at each factor of the integral product. -/
def ComponentRibetTests.FamilySource {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (tests : ComponentRibetTests F p proj matrix θ) (accept : ℕ → Prop) : Prop := by
  cases tests with
  | single test => exact test.FamilySource accept
  | product e test => exact ∀ j, (test j).FamilySource accept

theorem ComponentRibetTests.det_mem_of_family {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (tests : ComponentRibetTests F p proj matrix θ) (cusp : tests.CuspCongruence) {bound : ℕ}
    (source : tests.FamilySource (fun k ↦ max 2 bound < k ∧ Odd k)) :
    proj matrix.det ∈ Ideal.span {proj θ} := by
  cases tests with
  | single t => exact t.det_mem_of_family (t.cuspAtOddWeight cusp bound) source
  | product e t => exact mem_span_of_product e _ _ fun j ↦
      (t j).det_mem_of_family ((t j).cuspAtOddWeight (cusp j) bound) (source j)

theorem ComponentRibetTests.det_mem_of_weight_above {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (tests : ComponentRibetTests F p proj matrix θ) {bound : ℕ}
    (cusp : tests.CuspCongruence)
    (source : LocalizedAttachmentAbove F p bound) : proj matrix.det ∈ Ideal.span {proj θ} := by
  cases tests with
  | single t => exact t.det_mem_of_weight_above cusp source
  | product e t => exact mem_span_of_product e _ _ fun j ↦ (t j).det_mem_of_weight_above (cusp j) source

theorem ComponentRibetTests.det_mem_of_weight {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (tests : ComponentRibetTests F p proj matrix θ) (cusp : tests.CuspAtPrecision)
    (source : LocalizedAttachmentInput F p) : proj matrix.det ∈ Ideal.span {proj θ} := by
  cases tests with
  | single t => exact t.det_mem_of_weight cusp source
  | product e t => exact mem_span_of_product e _ _ fun j ↦ (t j).det_mem_of_weight (cusp j) source

theorem ComponentRibetTests.cuspAtPrecision_of_cofinal {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (tests : ComponentRibetTests F p proj matrix θ) (cusp : tests.CuspCongruence) (bound : ℕ := 2) :
    tests.CuspAtPrecision (max 2 bound) := by
  cases tests with
  | single t => exact t.cuspAtPrecision_of_cofinal cusp bound
  | product e t => exact fun j ↦ (t j).cuspAtPrecision_of_cofinal (cusp j) bound

theorem ComponentRibetTests.det_mem_of_attachment {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (tests : ComponentRibetTests F p proj matrix θ) (cusp : tests.CuspCongruence)
    (source : LocalizedAttachmentInput F p) : proj matrix.det ∈ Ideal.span {proj θ} :=
  tests.det_mem_of_weight (tests.cuspAtPrecision_of_cofinal cusp) source

/-- The full character test allows extending the nonvanishing coefficient order for
the Hilbert eigensystems. Only contraction of the particular Stickelberger ideal is
needed to descend the calculation. The determinant and its index are taken in the
original integral component. -/
inductive IntegralRibetIndex (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [Algebra F Ω]
    (p : ℕ) [Fact p.Prime] (matrix : Matrix (Fin s) (Fin s) B) (θ : B) : Type 1 where
  | components {R Z R' : Type} [CommRing R] [CommRing Z] [CommRing R']
    (π : B →+* R) (ζ : B →+* Z) (pr : Function.Surjective π)
    (joint : ∀ x : B, π x = 0 → ζ x = 0 → x = 0)
    (zero_det : ζ matrix.det = 0) (zero_theta : ζ θ = 0)
    (extend : R →+* R') (contract : (Ideal.span {extend (π θ)}).comap extend ≤ Ideal.span {π θ})
    (class_number : RibetIndexComparison (π matrix.det) (π θ))
    (hilbert : ComponentRibetTests F p (extend.comp π) matrix θ)

/-- The congruence on precisely the character component selected for the index. -/
def IntegralRibetIndex.CuspCongruence {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : IntegralRibetIndex F p matrix θ) : Prop := by
  cases test with
  | components π ζ pr joint hd ht extend contract index hilbert => exact hilbert.CuspCongruence

def IntegralRibetIndex.CuspAtPrecision {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : IntegralRibetIndex F p matrix θ) : Prop := by
  cases test with
  | components π ζ pr joint hd ht extend contract index hilbert => exact hilbert.CuspAtPrecision

/-- Upper inclusion, equality by the arithmetic index, and gluing at the zero values. -/
theorem IntegralRibetIndex.ideal_eq_of_weight {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : IntegralRibetIndex F p matrix θ) (cusp : test.CuspAtPrecision)
    (source : LocalizedAttachmentInput F p) :
    Ideal.span {matrix.det} = Ideal.span {θ} := by
  cases test with
  | components π ζ pr joint hd ht extend contract index hilbert =>
    exact ribet_det_span_of_index matrix θ π ζ pr joint hd ht
      (contract (hilbert.det_mem_of_weight cusp source)) index

/-- The source on the character components used in this index calculation. -/
def IntegralRibetIndex.FamilySource {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : IntegralRibetIndex F p matrix θ) (bound : ℕ) : Prop := by
  cases test with
  | components π ζ pr joint hd ht extend contract index hilbert =>
    exact hilbert.FamilySource (fun k ↦ max 2 bound < k ∧ Odd k)

theorem IntegralRibetIndex.ideal_eq_of_family {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : IntegralRibetIndex F p matrix θ) (cusp : test.CuspCongruence) {bound : ℕ}
    (source : test.FamilySource bound) : Ideal.span {matrix.det} = Ideal.span {θ} := by
  cases test with
  | components π ζ pr joint hd ht extend contract index hilbert =>
    exact ribet_det_span_of_index matrix θ π ζ pr joint hd ht
      (contract (hilbert.det_mem_of_family cusp (bound := bound) source)) index

/-- At each nonunit tame fibre choose a weight above the representation bound
at its own comparison precision. The same determinant and H5 index glue the ideals. -/
theorem IntegralRibetIndex.ideal_eq_of_attachment_above {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : IntegralRibetIndex F p matrix θ) (cusp : test.CuspCongruence) {bound : ℕ}
    (source : LocalizedAttachmentAbove F p bound) :
    Ideal.span {matrix.det} = Ideal.span {θ} := by
  cases test with
  | components π ζ pr joint hd ht extend contract index hilbert =>
    exact ribet_det_span_of_index matrix θ π ζ pr joint hd ht
      (contract (hilbert.det_mem_of_weight_above cusp source)) index

/-- Upper inclusion, equality by the arithmetic index, and gluing at the zero values. -/
theorem IntegralRibetIndex.ideal_eq_of_attachment {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : IntegralRibetIndex F p matrix θ) (cusp : test.CuspCongruence)
    (source : LocalizedAttachmentInput F p) :
    Ideal.span {matrix.det} = Ideal.span {θ} := by
  refine test.ideal_eq_of_weight ?_ source
  cases test with
  | components π ζ pr joint hd ht extend contract index hilbert => exact hilbert.cuspAtPrecision_of_cofinal cusp

/-- Use the attachment supplied by the compact ordinary family. -/
theorem CofinalRibetTest.det_mem {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : CofinalRibetTest F p proj matrix θ) (cusp : test.CuspCongruence)
    (G : StabilizedGlobalInput F p)
    (ord : StabilizedOrdinaryInput F p G) (irr : StabilizedIrreducibilityInput F p G) :
    proj matrix.det ∈ Ideal.span {proj θ} :=
  test.det_mem_of_attachment cusp (LocalizedAttachmentInput.of_global G ord irr)

/-- Use the attachment supplied by the compact ordinary family. -/
theorem IntegralRibetIndex.ideal_eq {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : IntegralRibetIndex F p matrix θ) (cusp : test.CuspCongruence)
    (G : StabilizedGlobalInput F p)
    (ord : StabilizedOrdinaryInput F p G) (irr : StabilizedIrreducibilityInput F p G) :
    Ideal.span {matrix.det} = Ideal.span {θ} :=
  test.ideal_eq_of_attachment cusp (LocalizedAttachmentInput.of_global G ord irr)

end ERH.DKRibet
