import GbSexticCrossedBundle
import Mathlib.Analysis.SpecialFunctions.Log.Base
import OAI.NumberTheory.DirichletL.GaussSum.CubicTrace
import OAI.NumberTheory.DirichletL.PrimeRows.IdealGenerators
import OAI.NumberTheory.DirichletL.QuadraticSieve.CoefficientCancellation
import OAI.NumberTheory.DirichletL.Mellin.SixthPowerAverage
import OAI.NumberTheory.DirichletL.Eisenstein.ConjugateLevelAction
import OAI.NumberTheory.DirichletL.Eisenstein.RamifiedNormWeights
import OAI.NumberTheory.DirichletL.RowCompletion.SupportBounds
import OAI.NumberTheory.DirichletL.PrimeRows.NormFiberExtraction
import OAI.NumberTheory.DirichletL.Eisenstein.CompactEnergyFamilies

/-!
# Opposite sextic row phases on disjoint radical moduli

The reduction uses the reciprocity formula in `Eisenstein/ConjugateLevelAction` and
trace CRT in `Arithmetic/EisensteinEmbedding`. The coefficient is independent
of the choice of local additive sign only if that sign is accounted for in the
two local Gauss sums.
-/

namespace OAI.DisjointSexticGauss
open scoped BigOperators Classical
open ActualEisensteinCubic ActualEisensteinCoordinates CanonicalRowCompletion
open CanonicalQuadraticSieve UniqueFactorizationMonoid
open EisensteinEmbedding ConcreteTraceCRT

noncomputable section
local notation "O" => ActualEisensteinCubic.O
local notation "J[" a "]" => (Ideal.span ({a} : Set O))

/-- The row depends only on residues at its supporting prime ideals.
This is the argument of `idealRowHom_congr_mod` from `Cusp/WeylRepresentatives`,
with a hypothesis at each prime in place of congruence modulo the full ideal. -/
private theorem row_congr_at_factors (A : Ideal O) (hA : Supported A) {x y : O}
    (hxy : ∀ P ∈ normalizedFactors A, x - y ∈ P) :
    idealRowHom x A = idealRowHom y A := by
  change (if A = 0 then 0 else _) = (if A = 0 then 0 else _)
  rw [ite_eq_right hA.1, ite_eq_right hA.1]
  congr 1
  apply Multiset.map_congr rfl
  intro P hP
  unfold localRowValue
  split_ifs with hp
  · let : P.IsMaximal := hp.1
    congr 1
    exact Ideal.Quotient.eq.mpr (hxy P hP)
  · rfl

private theorem row_mul_star_of_coprime (a b : O)
    (hb : Supported J[b]) (hc : IsCoprime J[a] J[b]) :
    idealRowHom a J[b] * star (idealRowHom a J[b]) = 1 := by
  obtain ⟨u,v,huv⟩ :=
    IdealGaussCRT.bezout_of_principal_coprime (a := a) (b := b) hc
  have hx : a * u - 1 ∈ J[b] := by
    apply Ideal.mem_span_singleton.mpr
    refine ⟨-v, ?_⟩
    linear_combination huv
  have hrow : idealRowHom (a * u) J[b] = 1 := by
    rw [row_congr_at_factors J[b] hb
      (fun P hP => ((Ideal.mem_normalizedFactors_iff hb.1).mp hP).2 hx)]
    exact idealRowHom_one_supported _ hb
  rw [idealRowHom_argument_mul] at hrow
  have hnprod : ‖idealRowHom a J[b]‖ * ‖idealRowHom u J[b]‖ = 1 := by
    rw [← norm_mul, hrow, norm_one]
  have hnorm : ‖idealRowHom a J[b]‖ = 1 :=
    le_antisymm (idealRowHom_norm a J[b]) (by
      calc
        1 = ‖idealRowHom a J[b]‖ * ‖idealRowHom u J[b]‖ := hnprod.symm
        _ ≤ ‖idealRowHom a J[b]‖ :=
          mul_le_of_le_one_right (norm_nonneg _) (idealRowHom_norm u J[b]))
  rw [← starRingEnd_apply, Complex.mul_conj', hnorm]
  norm_num

/-- The radical row cancels in the opposite-character cross phase.
The two remaining rows have the same radical arguments and the excess ideal moduli. -/
theorem opposite_phase (a b : O) (A B Aextra Bextra : Ideal O)
    (hA : A = J[a] * Aextra) (hB : B = J[b] * Bextra)
    (hpa : lambda ^ 2 ∣ a - 1) (hpb : lambda ^ 2 ∣ b - 1)
    (ha : Supported J[a]) (hb : Supported J[b])
    (hcop : IsCoprime J[a] J[b]) :
    idealRowHom b A * star (idealRowHom a B) =
      MixedCrossSeparation.quadraticRayPair (residue a) (residue b) *
        (idealRowHom b Aextra * star (idealRowHom a Bextra)) := by
  rw [hA, hB, map_mul, map_mul, star_mul,
    idealRowHom_primary_reciprocity_ray a b hpa hpb ha hb]
  calc
    _ = MixedCrossSeparation.quadraticRayPair (residue a) (residue b) *
        (idealRowHom a J[b] * star (idealRowHom a J[b])) *
        (idealRowHom b Aextra * star (idealRowHom a Bextra)) := by ring
    _ = _ := by rw [row_mul_star_of_coprime a b hb hcop, mul_one]

theorem same_phase (a b : O) (A B Aextra Bextra : Ideal O)
    (hA : A = J[a] * Aextra) (hB : B = J[b] * Bextra)
    (hpa : lambda ^ 2 ∣ a - 1) (hpb : lambda ^ 2 ∣ b - 1)
    (ha : Supported J[a]) (hb : Supported J[b]) :
    idealRowHom b A * idealRowHom a B =
      MixedCrossSeparation.quadraticRayPair (residue a) (residue b) *
        idealRowHom a J[b] ^ 2 * (idealRowHom b Aextra * idealRowHom a Bextra) := by
  rw [hA, hB, map_mul, map_mul, idealRowHom_primary_reciprocity_ray a b hpa hpb ha hb]
  ring


private theorem radical_row_eq (a : O) (A : Ideal O)
    (hA : Supported A) (hRad : A.radical = J[a]) {x y : O}
    (hxy : Ideal.Quotient.mk J[a] x = Ideal.Quotient.mk J[a] y) :
    idealRowHom x A = idealRowHom y A := by
  have hm := Ideal.Quotient.eq.mp hxy
  apply row_congr_at_factors A hA
  intro P hP
  have hmax := (supported_factors_good A hA P hP).1
  have hle : A.radical ≤ P :=
    hmax.isPrime.radical_le_iff.mpr ((Ideal.mem_normalizedFactors_iff hA.1).mp hP).2
  rw [hRad] at hle
  exact hle hm

private theorem row_of_nonunit (a : O) (A : Ideal O)
    (hA : Supported A) (hRad : A.radical = J[a]) (x : O)
    (hx : ¬ IsUnit (Ideal.Quotient.mk J[a] x)) : idealRowHom x A = 0 := by
  have hNot : ¬ IsCoprime A J[x] := by
    intro hc
    have ha : A ≤ J[a] := hRad ▸ Ideal.le_radical
    apply hx
    apply (CubicEisenstein.isUnit_quotient_iff_sup J[a] x).mpr
    apply top_le_iff.mp
    rw [← hc.sup_eq]
    exact sup_le_sup_right ha _
  have hp : ∃ P ∈ normalizedFactors A, x ∈ P := by
    by_contra! hh
    apply hNot
    have hcop : ∀ P ∈ normalizedFactors A, IsCoprime P J[x] := by
      intro P hP
      have hmax := (supported_factors_good A hA P hP).1
      rw [Ideal.isCoprime_iff_codisjoint,
        ← (Ideal.isMaximal_def.mp hmax).not_le_iff_codisjoint,
        Ideal.span_singleton_le_iff_mem]
      exact hh P hP
    have hprod (s : Multiset (Ideal O)) :
        (∀ P ∈ s, IsCoprime P J[x]) → IsCoprime s.prod J[x] := by
      induction s using Multiset.induction_on with
      | empty =>
        intro _
        change IsCoprime (1 : Ideal O) J[x]
        exact isCoprime_one_left
      | cons P s ih =>
        intro hs
        rw [Multiset.prod_cons, IsCoprime.mul_left_iff]
        exact ⟨hs P (Multiset.mem_cons_self _ _),
          ih (fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ))⟩
    rw [← Ideal.prod_normalizedFactors_eq_self hA.1]
    exact hprod _ hcop
  obtain ⟨P,hP,hxP⟩ := hp
  have hgood := supported_factors_good A hA P hP
  let : P.IsMaximal := hgood.1
  have hvalue : localRowValue x P = 0 := by
    rw [localRowValue_good x P hgood.2.1, Ideal.Quotient.eq_zero_iff_mem.mpr hxP,
      MulChar.map_zero]
  change (if A = 0 then 0 else _) = 0
  rw [ite_eq_right hA.1]
  exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨P,hP,hvalue⟩)

/-- The complete sextic row of a supported ideal is periodic modulo its radical.
Its extension by zero on nonunits therefore gives a character of that quotient. -/
def radicalCharacter (a : O) (A : Ideal O) (hA : Supported A)
    (hRad : A.radical = J[a]) : MulChar (O ⧸ J[a]) ℂ where
  toFun x := idealRowHom (Quotient.out x) A
  map_one' := by
    have hrep : Ideal.Quotient.mk J[a] (Quotient.out (1 : O ⧸ J[a])) = Ideal.Quotient.mk J[a] 1 := by
      rw [Ideal.Quotient.mk_out, map_one]
    rw [radical_row_eq a A hA hRad hrep, idealRowHom_one_supported _ hA]
  map_mul' x y := by
    have hrep : Ideal.Quotient.mk J[a] (Quotient.out (x * y)) =
        Ideal.Quotient.mk J[a] (Quotient.out x * Quotient.out y) := by
      simp only [Ideal.Quotient.mk_out, map_mul]
    rw [radical_row_eq a A hA hRad hrep, idealRowHom_argument_mul]
  map_nonunit' x hx := by
    apply row_of_nonunit a A hA hRad
    rwa [Ideal.Quotient.mk_out]

@[simp] theorem radicalCharacter_mk (a : O) (A : Ideal O) (hA : Supported A)
    (hRad : A.radical = J[a]) (x : O) :
    radicalCharacter a A hA hRad (Ideal.Quotient.mk J[a] x) = idealRowHom x A := by
  apply radical_row_eq a A hA hRad
  exact Ideal.Quotient.mk_out _

/-- With the same additive sign, an inverse multiplicative character contributes
a parity factor when its Gauss sum is written as a complex conjugate. -/
theorem gaussSum_inv_eq_parity_mul_star {R : Type*} [CommRing R] [Fintype R]
    (χ : MulChar R ℂ) (ψ : AddChar R ℂ) :
    gaussSum χ⁻¹ ψ = χ (-1) * star (gaussSum χ ψ) := by
  rw [star_gaussSum_eq]
  have h := gaussSum_mulShift_eq χ⁻¹ ψ (-1 : Rˣ)
  rw [Units.coe_neg_one, ← ψ.inv_mulShift, inv_inv] at h
  have hs : χ (-1) * χ (-1) = 1 := by
    rw [← map_mul, neg_mul_neg, one_mul, map_one]
  rw [h, ← mul_assoc, hs, one_mul]

private def positiveTrace (a : O) (ha : a ≠ 0) : AddChar (O ⧸ J[a]) ℂ :=
  eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates a ha

def normalizedRowGauss (a : O) (ha : a ≠ 0) [Fintype (O ⧸ J[a])]
    (χ : MulChar (O ⧸ J[a]) ℂ) : ℂ :=
  gaussSum χ (positiveTrace a ha) / (‖eisEmbedding a‖ : ℂ)

/-- Trace CRT for the two radical quotients, specialized to opposite sextic rows.
The local evaluation hypotheses permit any presentation of the extended rows as
multiplicative characters on the radical quotients. -/
theorem normalized_opposite_gauss (a b : O) (A B Aextra Bextra : Ideal O)
    (hA : A = J[a] * Aextra) (hB : B = J[b] * Bextra)
    (hpa : lambda ^ 2 ∣ a - 1) (hpb : lambda ^ 2 ∣ b - 1)
    (ha : Supported J[a]) (hb : Supported J[b])
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hcop : IsCoprime J[a] J[b])
    [Fintype (O ⧸ J[a] * J[b])] [Fintype (O ⧸ J[a])] [Fintype (O ⧸ J[b])]
    (χa : MulChar (O ⧸ J[a]) ℂ) (χb : MulChar (O ⧸ J[b]) ℂ)
    (hχa : χa (Ideal.Quotient.mk J[a] b) = idealRowHom b A)
    (hχb : χb (Ideal.Quotient.mk J[b] a) = idealRowHom a B) :
    (∑ x : O ⧸ J[a] * J[b],
      χa (Ideal.Quotient.factor (Ideal.mul_le_left : J[a] * J[b] ≤ J[a]) x) *
      χb⁻¹ (Ideal.Quotient.factor (Ideal.mul_le_right : J[a] * J[b] ≤ J[b]) x) *
      eisTraceProdChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates
        a b ha0 hb0 x) / ((‖eisEmbedding a‖ : ℂ) * (‖eisEmbedding b‖ : ℂ)) =
      (MixedCrossSeparation.quadraticRayPair (residue a) (residue b) *
        (idealRowHom b Aextra * star (idealRowHom a Bextra)) * χb (-1)) *
      (normalizedRowGauss a ha0 χa * star (normalizedRowGauss b hb0 χb)) := by
  have h := ConcreteBreveE.gauss_sum_breveE_actual_O a b ha0 hb0 hcop χa χb⁻¹
  change _ = χa (Ideal.Quotient.mk J[a] b) * χb⁻¹ (Ideal.Quotient.mk J[b] a) *
    gaussSum χa (positiveTrace a ha0) * gaussSum χb⁻¹ (positiveTrace b hb0) at h
  rw [← MulChar.star_apply', hχa, hχb, opposite_phase a b A B Aextra Bextra
    hA hB hpa hpb ha hb hcop, gaussSum_inv_eq_parity_mul_star] at h
  rw [h, normalizedRowGauss, normalizedRowGauss, star_div₀, Complex.star_def,
    Complex.conj_ofReal]
  ring


/-- The exact normalized pair formula for the canonical characters on the
radicals of the two ideals. -/
theorem normalized_opposite_gauss_of_radical (a b : O) (A B Aextra Bextra : Ideal O)
    (hA : A = J[a] * Aextra) (hB : B = J[b] * Bextra)
    (hpa : lambda ^ 2 ∣ a - 1) (hpb : lambda ^ 2 ∣ b - 1)
    (ha : Supported J[a]) (hb : Supported J[b])
    (hAs : Supported A) (hBs : Supported B)
    (hAr : A.radical = J[a]) (hBr : B.radical = J[b])
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hcop : IsCoprime J[a] J[b])
    [Fintype (O ⧸ J[a] * J[b])] [Fintype (O ⧸ J[a])] [Fintype (O ⧸ J[b])] :
    let χa := radicalCharacter a A hAs hAr
    let χb := radicalCharacter b B hBs hBr
    (∑ x : O ⧸ J[a] * J[b],
      χa (Ideal.Quotient.factor (Ideal.mul_le_left : J[a] * J[b] ≤ J[a]) x) *
      χb⁻¹ (Ideal.Quotient.factor (Ideal.mul_le_right : J[a] * J[b] ≤ J[b]) x) *
      eisTraceProdChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates
        a b ha0 hb0 x) / ((‖eisEmbedding a‖ : ℂ) * (‖eisEmbedding b‖ : ℂ)) =
      (MixedCrossSeparation.quadraticRayPair (residue a) (residue b) *
        (idealRowHom b Aextra * star (idealRowHom a Bextra)) * χb (-1)) *
      (normalizedRowGauss a ha0 χa * star (normalizedRowGauss b hb0 χb)) := by
  dsimp only
  exact normalized_opposite_gauss a b A B Aextra Bextra hA hB hpa hpb ha hb ha0 hb0 hcop
    _ _ (radicalCharacter_mk a A hAs hAr b) (radicalCharacter_mk b B hBs hBr a)

end
end OAI.DisjointSexticGauss

#print axioms OAI.DisjointSexticGauss.opposite_phase
#print axioms OAI.DisjointSexticGauss.normalized_opposite_gauss
#print axioms OAI.DisjointSexticGauss.normalized_opposite_gauss_of_radical

/-!
# Opposite sextic rows in the disjoint-pair radial Poisson formula

Replay after `DisjointSexticGaussPhase.lean` with the additional import
`OAI.NumberTheory.DirichletL.GaussSum.CubicTrace`.
-/

namespace OAI.DisjointSexticGauss
open scoped BigOperators Classical SchwartzMap
open ActualEisensteinCubic CanonicalRowCompletion CanonicalQuadraticSieve
open EisensteinEmbedding ConcreteTraceCRT EisensteinSchwartzPoisson
open FiniteGaussPhase GaussGeneratorTransport

noncomputable section
local notation "O" => ActualEisensteinCubic.O
local notation "J[" a "]" => (Ideal.span ({a} : Set O))

abbrev primeIdeals {ι : Type*} (p : ι → O) : ι → Ideal O := fun i => J[p i]

/-- The product of local sextic characters with positive exponents is the
extended row on the corresponding product of prime ideal powers. -/
theorem finiteSexticRow_eq_idealRowHom_pow {ι : Type*} [Fintype ι]
    (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hgood : ∀ i, lambda ∉ P i) (j : ι → ℕ) (hj : ∀ i, j i ≠ 0) (z : O) :
    finiteSexticRow P hgood j z = idealRowHom z (∏ i, P i ^ j i) := by
  rw [finiteSexticRow, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow, idealRowHom_prime z (P i) (hgood i)]
  exact MulChar.pow_apply' (canonicalSextic (P i) (hgood i)) (hj i) (Ideal.Quotient.mk (P i) z)

/-- On a radical quotient, the actual complete sextic row equals the canonical
finite CRT row when the modulus is a product of prime ideal powers. -/
theorem principalSexticRow_eq_radicalCharacter {ι : Type*} [Fintype ι]
    (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime P))
    (hgood : ∀ i, lambda ∉ P i) (j : ι → ℕ) (hj : ∀ i, j i ≠ 0)
    (a : O) (ha : J[a] = ∏ i, P i)
    (hA : Supported (∏ i, P i ^ j i)) (hAr : (∏ i, P i ^ j i).radical = J[a])
    (x : O ⧸ J[a]) :
    principalSexticRow P hcop hgood j a ha x =
      radicalCharacter a (∏ i, P i ^ j i) hA hAr x := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [principalSexticRow_mk, radicalCharacter_mk, finiteSexticRow_eq_idealRowHom_pow P hgood j hj]

private theorem complementary_sextic_power
    (P : Ideal O) [P.IsMaximal] (hgood : lambda ∉ P) (k : ℕ) (hk : k ≤ 6) :
    canonicalSextic P hgood ^ (6 - k) = (canonicalSextic P hgood ^ k)⁻¹ := by
  apply mul_right_cancel (b := canonicalSextic P hgood ^ k)
  rw [← pow_add, Nat.sub_add_cancel hk, canonicalSextic_pow_six, inv_mul_cancel]

/-- The combined local exponents are positive on the left and complementary
on the right, giving exactly the opposite-character product on the lattice. -/
theorem finiteSexticRow_sum_opposite {ι κ : Type*} [Fintype ι] [Fintype κ]
    (R : ι ⊕ κ → Ideal O) [∀ t, (R t).IsMaximal]
    (hR : ∀ t, lambda ∉ R t)
    (j : ι → ℕ) (k : κ → ℕ) (hk : ∀ t, k t ≤ 6) (z : O) :
    finiteSexticRow R hR (Sum.elim j (fun i => 6 - k i)) z =
      finiteSexticRow (fun i => R (.inl i)) (fun i => hR (.inl i)) j z *
        star (finiteSexticRow (fun i => R (.inr i)) (fun i => hR (.inr i)) k z) := by
  rw [finiteSexticRow, Fintype.prod_sum_type, finiteSexticRow, finiteSexticRow, star_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change (canonicalSextic (R (.inr i)) (hR (.inr i)) ^ (6 - k i))
      (Ideal.Quotient.mk (R (.inr i)) z) =
    star ((canonicalSextic (R (.inr i)) (hR (.inr i)) ^ k i)
      (Ideal.Quotient.mk (R (.inr i)) z))
  rw [complementary_sextic_power _ _ (k i) (hk i), MulChar.star_apply']

/-- Transport the normalized Gauss sum at the product generator to the
two-block trace CRT. The character match is checked on representatives. -/
theorem canonicalProductGauss_eq_pair_sum {ι : Type*} [Fintype ι]
    (p : ι → O) (hp : ∀ i, p i ≠ 0) [∀ i, (J[p i]).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (primeIdeals p)))
    (hgood : ∀ i, lambda ∉ J[p i]) (j : ι → ℕ)
    (a b : O) (ha : a ≠ 0) (hb : b ≠ 0) (hcp : (∏ i, p i) = a * b)
    [Fintype (O ⧸ J[a] * J[b])]
    (χa : MulChar (O ⧸ J[a]) ℂ) (χb : MulChar (O ⧸ J[b]) ℂ)
    (hrow : ∀ z, finiteSexticRow (primeIdeals p) hgood j z =
      χa (Ideal.Quotient.mk J[a] z) * star (χb (Ideal.Quotient.mk J[b] z))) :
    canonicalProductGauss p hp hcop hgood j =
      (∑ x : O ⧸ J[a] * J[b],
        χa (Ideal.Quotient.factor (Ideal.mul_le_left : J[a] * J[b] ≤ J[a]) x) *
        χb⁻¹ (Ideal.Quotient.factor (Ideal.mul_le_right : J[a] * J[b] ≤ J[b]) x) *
        eisTraceProdChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates
          a b ha hb x) / ((‖eisEmbedding a‖ : ℂ) * (‖eisEmbedding b‖ : ℂ)) := by
  let c : O := ∏ i, p i
  let hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
  let : Finite (O ⧸ J[c]) := finite_quotient_span hc
  let : Fintype (O ⧸ J[c]) := Fintype.ofFinite _
  let e : (O ⧸ J[a] * J[b]) ≃+* (O ⧸ J[c]) :=
    Ideal.quotEquivOfEq (by rw [Ideal.span_singleton_mul_span_singleton, ← hcp])
  change
    (∑ x : O ⧸ J[c],
      (∏ i, (canonicalSextic J[p i] (hgood i) ^ j i) (productElementCRT p hcop x i)) *
      eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates c hc x)
      / (‖eisEmbedding c‖ : ℂ) = _
  have hn : (‖eisEmbedding c‖ : ℂ) =
      (‖eisEmbedding a‖ : ℂ) * (‖eisEmbedding b‖ : ℂ) := by
    change (‖eisEmbedding (∏ i, p i)‖ : ℂ) = _
    rw [hcp, map_mul, norm_mul, Complex.ofReal_mul]
  rw [hn]
  congr 1
  rw [← Equiv.sum_comp e.toEquiv]
  apply Finset.sum_congr rfl
  intro x _
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, e, Ideal.quotEquivOfEq_mk,
    Ideal.Quotient.factor_mk]
  have htrace :
      eisTraceModChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates
        c hc (Ideal.Quotient.mk J[c] z) =
      eisTraceProdChar ShortDraftTrace.breveE ConcreteBreveE.breveE_period_coordinates
        a b ha hb (Ideal.Quotient.mk (J[a] * J[b]) z) := by
    change ShortDraftTrace.breveE (eisEmbedding z / (eisEmbedding c * eisLam)) =
      ShortDraftTrace.breveE (eisEmbedding z / (eisEmbedding (a * b) * eisLam))
    rw [show c = a * b from hcp]
  change finiteSexticRow (primeIdeals p) hgood j z * _ = _
  let : Finite (O ⧸ J[b]) := finite_quotient_span hb
  let : Finite (O ⧸ J[b])ˣ := Finite.of_injective Units.val Units.val_injective
  rw [hrow, MulChar.star_apply', htrace]


/-- The radial Poisson formula for disjoint opposite sextic rows of supported
power-free ideals. Its front factor is expressed using the two radical Gauss
sums, the finite ray phase, the excess rows, and the parity of the right row. -/
theorem primary_radical_pair_poisson {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → O) (q : κ → O) (hp : ∀ i, p i ≠ 0) (hq : ∀ k, q k ≠ 0)
    [∀ i, (J[p i]).IsMaximal] [∀ k, (J[q k]).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime (primeIdeals (Sum.elim p q))))
    (hgoodP : ∀ i, lambda ∉ J[p i]) (hgoodQ : ∀ k, lambda ∉ J[q k])
    (hcharP : ∀ i, ringChar (O ⧸ J[p i]) ≠ 2)
    (hcharQ : ∀ k, ringChar (O ⧸ J[q k]) ≠ 2)
    (j : ι → ℕ) (k : κ → ℕ)
    (hj0 : ∀ i, j i ≠ 0) (hk0 : ∀ i, k i ≠ 0)
    (hj6 : ∀ i, j i < 6) (hk6 : ∀ i, k i < 6)
    (a b : O) (ha : a ≠ 0) (hb : b ≠ 0)
    (hpa : lambda ^ 2 ∣ a - 1) (hpb : lambda ^ 2 ∣ b - 1)
    (hap : (∏ i, p i) = a) (hbq : (∏ i, q i) = b)
    (has : Supported J[a]) (hbs : Supported J[b]) (hab : IsCoprime J[a] J[b])
    (A B Aextra Bextra : Ideal O)
    (hApow : A = ∏ i, J[p i] ^ j i) (hBpow : B = ∏ i, J[q i] ^ k i)
    (hA : A = J[a] * Aextra) (hB : B = J[b] * Bextra)
    (hAs : Supported A) (hBs : Supported B)
    (hAr : A.radical = J[a]) (hBr : B.radical = J[b])
    [Fintype (O ⧸ J[a])] [Fintype (O ⧸ J[b])]
    (W : 𝓢(ℝ, ℂ)) (scale : ℝ) (hscale : 0 < scale) :
    let χa := radicalCharacter a A hAs hAr
    let χb := radicalCharacter b B hBs hBr
    let row := fun z => idealRowHom z A * star (idealRowHom z B)
    let phase := MixedCrossSeparation.quadraticRayPair (ActualEisensteinCoordinates.residue a)
      (ActualEisensteinCoordinates.residue b) *
      (idealRowHom b Aextra * star (idealRowHom a Bextra)) * χb (-1)
    let g := phase * (normalizedRowGauss a ha χa * star (normalizedRowGauss b hb χb))
    (∑' z : O, row z * W (‖eisEmbedding z‖ ^ 2 / scale)) =
      ((scale : ℂ) * g / (‖eisEmbedding (a * b)‖ : ℂ)) *
        ∑' h : O, star (row h) *
          paperRadialFourier W (scale * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding (a * b)‖ ^ 2) := by
  let pq : ι ⊕ κ → O := Sum.elim p q
  let e : ι ⊕ κ → ℕ := Sum.elim j (fun i => 6 - k i)
  let hpq : ∀ t, pq t ≠ 0 := fun t => match t with
    | .inl i => hp i
    | .inr l => hq l
  let : ∀ t, (J[pq t]).IsMaximal := fun t => match t with
    | .inl i => inferInstanceAs ((J[p i]).IsMaximal)
    | .inr l => inferInstanceAs ((J[q l]).IsMaximal)
  let hgood : ∀ t, lambda ∉ J[pq t] := fun t => match t with
    | .inl i => hgoodP i
    | .inr l => hgoodQ l
  let hchar : ∀ t, ringChar (O ⧸ J[pq t]) ≠ 2 := fun t => match t with
    | .inl i => hcharP i
    | .inr l => hcharQ l
  have he0 : ∀ t, e t ≠ 0 := by
    intro t
    cases t with
    | inl i => exact hj0 i
    | inr l => exact Nat.sub_ne_zero_of_lt (hk6 l)
  have he6 : ∀ t, e t < 6 := by
    intro t
    cases t with
    | inl i => exact hj6 i
    | inr l => exact Nat.sub_lt (by decide : 0 < 6) (Nat.pos_of_ne_zero (hk0 l))
  have hprod : (∏ t, pq t) = a * b := by
    rw [Fintype.prod_sum_type]
    exact congrArg₂ (· * ·) hap hbq
  have hrow (z : O) : finiteSexticRow (primeIdeals pq) hgood e z =
      idealRowHom z A * star (idealRowHom z B) := by
    rw [finiteSexticRow_sum_opposite (primeIdeals pq) hgood j k (fun i => (hk6 i).le)]
    change finiteSexticRow (primeIdeals p) hgoodP j z *
      star (finiteSexticRow (primeIdeals q) hgoodQ k z) = _
    rw [finiteSexticRow_eq_idealRowHom_pow (primeIdeals p) hgoodP j hj0,
      finiteSexticRow_eq_idealRowHom_pow (primeIdeals q) hgoodQ k hk0, ← hApow, ← hBpow]
  let : Finite (O ⧸ J[a] * J[b]) := finite_quotient_product ha hb
  let : Fintype (O ⧸ J[a] * J[b]) := Fintype.ofFinite _
  let χa := radicalCharacter a A hAs hAr
  let χb := radicalCharacter b B hBs hBr
  have hgauss := canonicalProductGauss_eq_pair_sum pq hpq hcop hgood e a b ha hb hprod χa χb
    (fun z => by simpa only [χa, χb, radicalCharacter_mk] using hrow z)
  rw [normalized_opposite_gauss_of_radical a b A B Aextra Bextra hA hB
    hpa hpb has hbs hAs hBs hAr hBr ha hb hab] at hgauss
  have hpoisson := canonical_radial_poisson_product pq hpq hcop hgood hchar e he0 he6 W scale hscale
  rw [hgauss, hprod] at hpoisson
  simpa only [hrow] using hpoisson

end
end OAI.DisjointSexticGauss

#print axioms OAI.DisjointSexticGauss.finiteSexticRow_eq_idealRowHom_pow
#print axioms OAI.DisjointSexticGauss.principalSexticRow_eq_radicalCharacter
#print axioms OAI.DisjointSexticGauss.finiteSexticRow_sum_opposite
#print axioms OAI.DisjointSexticGauss.canonicalProductGauss_eq_pair_sum
#print axioms OAI.DisjointSexticGauss.primary_radical_pair_poisson

/-!
# Radial Poisson for two supported sixth-power-free ideals

Replay after `DisjointSexticGaussPhase.lean` and
`DisjointSexticPairPoisson.lean` with the import of
`OAI.NumberTheory.DirichletL.GaussSum.CubicTrace`.
-/

namespace OAI.DisjointSexticGauss
open scoped BigOperators Classical SchwartzMap
open ActualEisensteinCubic CanonicalRowCompletion CanonicalQuadraticSieve
open EisensteinEmbedding ConcreteTraceCRT EisensteinSchwartzPoisson
open UniqueFactorizationMonoid

noncomputable section
local notation "O" => ActualEisensteinCubic.O
local notation "J[" a "]" => (Ideal.span ({a} : Set O))

/-- A sixth-power-free ideal is divisible by no sixth power of a nonunit ideal. -/
def SixthPowerFree (A : Ideal O) : Prop :=
  ∀ D : Ideal O, D ^ 6 ∣ A → IsUnit D

/-- The primary generator of the radical, defined as the product of the
upstream primary prime generators for the distinct normalized factors. -/
def primaryRadical (A : Ideal O) : O :=
  ∏ P : CompletedGauss.PrimeIndex A, CompletedGauss.primaryPrime P.val

private def primeExponent (A : Ideal O) (P : CompletedGauss.PrimeIndex A) : ℕ :=
  (normalizedFactors A).count P.val

/-- The quotient of a supported ideal by its radical, defined by subtracting
one from every nonzero prime exponent. -/
def radicalExcess (A : Ideal O) : Ideal O :=
  ∏ P : CompletedGauss.PrimeIndex A, P.val ^ (primeExponent A P - 1)

private theorem primeIndex_mem (A : Ideal O) (P : CompletedGauss.PrimeIndex A) :
    P.val ∈ normalizedFactors A :=
  Multiset.mem_toFinset.mp P.property

private theorem primaryPrime_nonzero (A : Ideal O) (hA : Supported A)
    (P : CompletedGauss.PrimeIndex A) : CompletedGauss.primaryPrime P.val ≠ 0 :=
  CompletedGauss.primaryPrime_ne_zero P.val (hA.2 P.val (primeIndex_mem A P)).1

private theorem primaryPrime_span (A : Ideal O) (hA : Supported A)
    (P : CompletedGauss.PrimeIndex A) : J[CompletedGauss.primaryPrime P.val] = P.val :=
  (CompletedGauss.primaryPrime_spec P.val (primaryPrime_nonzero A hA P)).2.2.1

private theorem primeExponent_ne_zero (A : Ideal O) (P : CompletedGauss.PrimeIndex A) :
    primeExponent A P ≠ 0 :=
  Multiset.count_ne_zero.mpr (primeIndex_mem A P)

private theorem primeExponent_lt_six (A : Ideal O) (hA : Supported A)
    (hf : SixthPowerFree A) (P : CompletedGauss.PrimeIndex A) : primeExponent A P < 6 := by
  have hprime : Prime P.val := prime_of_normalized_factor P.val (primeIndex_mem A P)
  by_contra! hcount
  have hdiv : P.val ^ 6 ∣ A := by
    apply (dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero _ hprime.ne_zero) hA.1).mpr
    rw [hprime.irreducible.normalizedFactors_pow, normalize_eq]
    apply Multiset.le_iff_count.mpr
    intro Q
    by_cases hQP : P.val = Q
    · subst Q
      rwa [Multiset.count_replicate_self]
    · rw [Multiset.count_replicate, ite_eq_right hQP]
      exact Nat.zero_le _
  exact hprime.not_isUnit (hf _ hdiv)

private theorem primePow_product_eq (A : Ideal O) (hA : Supported A) :
    (∏ P : CompletedGauss.PrimeIndex A, P.val ^ primeExponent A P) = A := by
  rw [show (∏ P : CompletedGauss.PrimeIndex A, P.val ^ primeExponent A P) =
      ∏ P ∈ CompletedGauss.primeSupport A, P ^ (normalizedFactors A).count P from
    Finset.prod_coe_sort _ (fun P => P ^ (normalizedFactors A).count P)]
  exact ((Finset.prod_multiset_count (normalizedFactors A)).symm.trans
    (Ideal.prod_normalizedFactors_eq_self hA.1))

theorem primaryRadical_ne_zero (A : Ideal O) (hA : Supported A) : primaryRadical A ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun P _ => primaryPrime_nonzero A hA P)

theorem primaryRadical_primary (A : Ideal O) (hA : Supported A) :
    lambda ^ 2 ∣ primaryRadical A - 1 := by
  apply CompletedGauss.product_primary
  intro P
  exact (CompletedGauss.primaryPrime_spec P.val (primaryPrime_nonzero A hA P)).2.2.2

private theorem primaryRadical_span_as_product (A : Ideal O) (hA : Supported A) :
    J[primaryRadical A] = ∏ P : CompletedGauss.PrimeIndex A, P.val := by
  rw [primaryRadical, FiniteGaussPhase.span_finset_prod]
  exact Finset.prod_congr rfl (fun P _ => primaryPrime_span A hA P)

private theorem isCoprime_of_le_ideals {A B P Q : Ideal O}
    (hAB : IsCoprime A B) (hAP : A ≤ P) (hBQ : B ≤ Q) : IsCoprime P Q :=
  Ideal.isCoprime_iff_sup_eq.mpr <| top_le_iff.mp <|
    hAB.sup_eq ▸ sup_le_sup hAP hBQ

private theorem primeIndex_coprime (A : Ideal O) :
    Pairwise (Function.onFun IsCoprime (fun P : CompletedGauss.PrimeIndex A => P.val)) := by
  intro P Q hPQ
  apply Ideal.isCoprime_iff_sup_eq.mpr
  exact (Ideal.isMaximal_def.mp (inferInstance : P.val.IsMaximal)).sup_eq_top_of_ne
    (Ideal.isMaximal_def.mp (inferInstance : Q.val.IsMaximal))
    (fun h => hPQ (Subtype.ext h))

private theorem radical_primePow_product {ι : Type*} (P : ι → Ideal O)
    [∀ i, (P i).IsMaximal]
    (hcop : Pairwise (Function.onFun IsCoprime P))
    (j : ι → ℕ) (hj : ∀ i, j i ≠ 0) (s : Finset ι) :
    (∏ i ∈ s, P i ^ j i).radical = ∏ i ∈ s, P i := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Ideal.one_eq_top, Ideal.radical_top]
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Ideal.radical_mul,
        Ideal.radical_pow (P i) (hj i), (inferInstance : (P i).IsMaximal).isPrime.isRadical.radical, ih]
      symm
      apply Ideal.mul_eq_inf_of_coprime
      have hc : IsCoprime (P i) (∏ k ∈ s, P k) := by
        apply IsCoprime.prod_right
        intro k hk
        exact hcop (fun h => hi (h.symm ▸ hk))
      exact hc.sup_eq

theorem primaryRadical_span (A : Ideal O) (hA : Supported A) :
    J[primaryRadical A] = A.radical := by
  rw [primaryRadical_span_as_product A hA]
  exact (radical_primePow_product (fun P : CompletedGauss.PrimeIndex A => P.val)
    (primeIndex_coprime A) (primeExponent A) (primeExponent_ne_zero A) Finset.univ).symm.trans
    (congrArg Ideal.radical (primePow_product_eq A hA))

theorem primaryRadical_mul_excess (A : Ideal O) (hA : Supported A) :
    J[primaryRadical A] * radicalExcess A = A := by
  rw [primaryRadical_span_as_product A hA, radicalExcess, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ P : CompletedGauss.PrimeIndex A, P.val ^ primeExponent A P := by
      apply Finset.prod_congr rfl
      intro P _
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (primeExponent_ne_zero A P))]
    _ = A := primePow_product_eq A hA

theorem primaryRadical_squarefree (A : Ideal O) (hA : Supported A) :
    Squarefree J[primaryRadical A] := by
  have hprod : (∏ P : CompletedGauss.PrimeIndex A, P.val) = ∏ P ∈ CompletedGauss.primeSupport A, P :=
    Finset.prod_coe_sort (CompletedGauss.primeSupport A) (fun P : Ideal O => P)
  rw [primaryRadical_span_as_product A hA, hprod]
  exact IdealMobiusDivisorSum.squarefree_support_product (I := A) (S := CompletedGauss.primeSupport A)
    (fun _ h => h)

theorem primaryRadical_supported (A : Ideal O) (hA : Supported A) :
    Supported J[primaryRadical A] :=
  ((supported_mul_iff _ _).mp (primaryRadical_mul_excess A hA ▸ hA)).1

theorem radicalExcess_supported (A : Ideal O) (hA : Supported A) : Supported (radicalExcess A) :=
  ((supported_mul_iff _ _).mp (primaryRadical_mul_excess A hA ▸ hA)).2

/-- In the sixth-power-free range, every excess exponent is at most four. -/
theorem radicalExcess_dvd_radical_pow_four (A : Ideal O) (hA : Supported A)
    (hf : SixthPowerFree A) : radicalExcess A ∣ A.radical ^ 4 := by
  rw [← primaryRadical_span A hA, primaryRadical_span_as_product A hA, radicalExcess,
    ← Finset.prod_pow]
  apply Finset.prod_dvd_prod_of_dvd
  intro P _
  apply pow_dvd_pow
  have h := primeExponent_lt_six A hA hf P
  omega

private theorem pairwise_primaryPrime (A B : Ideal O)
    (hA : Supported A) (hB : Supported B) (hAB : IsCoprime A B) :
    Pairwise (Function.onFun IsCoprime
      (primeIdeals (Sum.elim
        (fun P : CompletedGauss.PrimeIndex A => CompletedGauss.primaryPrime P.val)
        (fun Q : CompletedGauss.PrimeIndex B => CompletedGauss.primaryPrime Q.val)))) := by
  intro i k hne
  rcases i with i | i <;> rcases k with k | k
  · change IsCoprime J[CompletedGauss.primaryPrime i.val] J[CompletedGauss.primaryPrime k.val]
    rw [primaryPrime_span A hA, primaryPrime_span A hA]
    exact primeIndex_coprime A (fun h => hne (congrArg Sum.inl h))
  · change IsCoprime J[CompletedGauss.primaryPrime i.val] J[CompletedGauss.primaryPrime k.val]
    rw [primaryPrime_span A hA, primaryPrime_span B hB]
    exact isCoprime_of_le_ideals hAB (CompletedGauss.primeIndex_le A hA.1 i)
      (CompletedGauss.primeIndex_le B hB.1 k)
  · change IsCoprime J[CompletedGauss.primaryPrime i.val] J[CompletedGauss.primaryPrime k.val]
    rw [primaryPrime_span B hB, primaryPrime_span A hA]
    exact isCoprime_of_le_ideals hAB.symm (CompletedGauss.primeIndex_le B hB.1 i)
      (CompletedGauss.primeIndex_le A hA.1 k)
  · change IsCoprime J[CompletedGauss.primaryPrime i.val] J[CompletedGauss.primaryPrime k.val]
    rw [primaryPrime_span B hB, primaryPrime_span B hB]
    exact primeIndex_coprime B (fun h => hne (congrArg Sum.inr h))

/-- The normalized Gauss sum of the original complete sextic row, taken on
the quotient by its squarefree radical and with the positive additive sign. -/
def idealRadicalGauss (A : Ideal O) (hA : Supported A) : ℂ :=
  let a := primaryRadical A
  let ha := primaryRadical_ne_zero A hA
  letI : Finite (O ⧸ J[a]) := finite_quotient_span ha
  letI : Fintype (O ⧸ J[a]) := Fintype.ofFinite _
  normalizedRowGauss a ha (radicalCharacter a A hA (primaryRadical_span A hA).symm)

/-- Exact radial Poisson for the opposite sextic rows of two coprime supported
sixth-power-free ideals. Only the original ideals and the Schwartz profile
are inputs; their prime labels, primary radicals and excesses are canonical. -/
theorem sixthPowerFree_pair_poisson (A B : Ideal O)
    (hA : Supported A) (hB : Supported B) (hAB : IsCoprime A B)
    (hAf : SixthPowerFree A) (hBf : SixthPowerFree B)
    (W : 𝓢(ℝ, ℂ)) (scale : ℝ) (hscale : 0 < scale) :
    let a := primaryRadical A
    let b := primaryRadical B
    let row := fun z => idealRowHom z A * star (idealRowHom z B)
    let phase := MixedCrossSeparation.quadraticRayPair (ActualEisensteinCoordinates.residue a)
      (ActualEisensteinCoordinates.residue b) *
      (idealRowHom b (radicalExcess A) * star (idealRowHom a (radicalExcess B))) *
      idealRowHom (-1) B
    let g := phase * (idealRadicalGauss A hA * star (idealRadicalGauss B hB))
    (∑' z : O, row z * W (‖eisEmbedding z‖ ^ 2 / scale)) =
      ((scale : ℂ) * g / (‖eisEmbedding (a * b)‖ : ℂ)) *
        ∑' h : O, star (row h) *
          paperRadialFourier W (scale * ‖eisEmbedding h‖ ^ 2 / ‖eisEmbedding (a * b)‖ ^ 2) := by
  let p (P : CompletedGauss.PrimeIndex A) := CompletedGauss.primaryPrime P.val
  let q (Q : CompletedGauss.PrimeIndex B) := CompletedGauss.primaryPrime Q.val
  let a := primaryRadical A
  let b := primaryRadical B
  have hpa (P : CompletedGauss.PrimeIndex A) : J[p P] = P.val := primaryPrime_span A hA P
  have hqb (Q : CompletedGauss.PrimeIndex B) : J[q Q] = Q.val := primaryPrime_span B hB Q
  let (P : CompletedGauss.PrimeIndex A) : J[p P].IsMaximal :=
    (hpa P).symm ▸ inferInstanceAs (P.val.IsMaximal)
  let (Q : CompletedGauss.PrimeIndex B) : J[q Q].IsMaximal :=
    (hqb Q).symm ▸ inferInstanceAs (Q.val.IsMaximal)
  have hgP (P : CompletedGauss.PrimeIndex A) : lambda ∉ J[p P] := by
    rw [hpa P]
    exact (hA.2 P.val (primeIndex_mem A P)).1
  have hgQ (Q : CompletedGauss.PrimeIndex B) : lambda ∉ J[q Q] := by
    rw [hqb Q]
    exact (hB.2 Q.val (primeIndex_mem B Q)).1
  have hcP (P : CompletedGauss.PrimeIndex A) : ringChar (O ⧸ J[p P]) ≠ 2 := by
    rw [hpa P]
    exact (hA.2 P.val (primeIndex_mem A P)).2
  have hcQ (Q : CompletedGauss.PrimeIndex B) : ringChar (O ⧸ J[q Q]) ≠ 2 := by
    rw [hqb Q]
    exact (hB.2 Q.val (primeIndex_mem B Q)).2
  have hpowA : A = ∏ P, J[p P] ^ primeExponent A P := by
    simp only [hpa, primePow_product_eq A hA]
  have hpowB : B = ∏ Q, J[q Q] ^ primeExponent B Q := by
    simp only [hqb, primePow_product_eq B hB]
  have ha : a ≠ 0 := primaryRadical_ne_zero A hA
  have hb : b ≠ 0 := primaryRadical_ne_zero B hB
  have hAr : A.radical = J[a] := (primaryRadical_span A hA).symm
  have hBr : B.radical = J[b] := (primaryRadical_span B hB).symm
  have hab : IsCoprime J[a] J[b] := by
    rw [← hAr, ← hBr]
    exact isCoprime_of_le_ideals hAB Ideal.le_radical Ideal.le_radical
  let : Finite (O ⧸ J[a]) := finite_quotient_span ha
  let : Fintype (O ⧸ J[a]) := Fintype.ofFinite _
  let : Finite (O ⧸ J[b]) := finite_quotient_span hb
  let : Fintype (O ⧸ J[b]) := Fintype.ofFinite _
  have hp := primary_radical_pair_poisson p q (primaryPrime_nonzero A hA)
    (primaryPrime_nonzero B hB) (pairwise_primaryPrime A B hA hB hAB) hgP hgQ hcP hcQ
    (primeExponent A) (primeExponent B) (primeExponent_ne_zero A) (primeExponent_ne_zero B)
    (primeExponent_lt_six A hA hAf) (primeExponent_lt_six B hB hBf)
    a b ha hb (primaryRadical_primary A hA) (primaryRadical_primary B hB) rfl rfl
    (primaryRadical_supported A hA) (primaryRadical_supported B hB) hab
    A B (radicalExcess A) (radicalExcess B) hpowA hpowB
    (primaryRadical_mul_excess A hA).symm (primaryRadical_mul_excess B hB).symm
    hA hB hAr hBr W scale hscale
  have hs : radicalCharacter b B hB hBr (-1) = idealRowHom (-1) B := by
    have hn : Ideal.Quotient.mk J[b] (-1 : O) = -1 := by
      rw [map_neg, map_one]
    rw [← hn]
    exact radicalCharacter_mk b B hB hBr (-1)
  simp only [idealRadicalGauss, hs] at hp ⊢
  exact hp

end
end OAI.DisjointSexticGauss

#print axioms OAI.DisjointSexticGauss.primaryRadical_squarefree
#print axioms OAI.DisjointSexticGauss.radicalExcess_supported
#print axioms OAI.DisjointSexticGauss.radicalExcess_dvd_radical_pow_four
#print axioms OAI.DisjointSexticGauss.sixthPowerFree_pair_poisson


namespace GoldbachSexticIdealPair

open OAI OAI.ActualEisensteinCubic
open OAI.CanonicalQuadraticSieve hiding O
open OAI.CanonicalRowCompletion
open OAI.IdealMobiusDivisorSum hiding O
open UniqueFactorizationMonoid
open scoped BigOperators Classical

/-- On a supported ideal, the square modulus of the sextic row is its unit indicator. -/
theorem idealRowHom_mul_star (D : Ideal O) (hD : Supported D) (z : O) :
    idealRowHom z D * star (idealRowHom z D) =
      if IsCoprime D (Ideal.span {z}) then 1 else 0 := by
  by_cases hcop : IsCoprime D (Ideal.span {z})
  · rw [ite_eq_left hcop]
    change idealRowHom z D * starRingEnd ℂ (idealRowHom z D) = 1
    rw [Complex.mul_conj']
    have hlocal (P : Ideal O) (hP : P ∈ normalizedFactors D) : ‖localRowValue z P‖ = 1 := by
      have hp := supported_factors_good D hD P hP
      let : P.IsMaximal := hp.1
      let : Field (O ⧸ P) := Ideal.Quotient.field P
      let : Fintype (O ⧸ P) := Fintype.ofFinite _
      have hz : z ∉ P := by
        intro hz
        have hle : D ⊔ Ideal.span {z} ≤ P :=
          sup_le (Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors hP))
            ((Ideal.span_singleton_le_iff_mem P).mpr hz)
        rw [hcop.sup_eq] at hle
        exact hp.1.ne_top (top_le_iff.mp hle)
      have hu : IsUnit (Ideal.Quotient.mk P z) :=
        isUnit_iff_ne_zero.mpr (fun he => hz (Ideal.Quotient.eq_zero_iff_mem.mp he))
      obtain ⟨u, hu⟩ := hu
      rw [localRowValue_good z P hp.2.1, ← hu]
      exact FiniteRayExpansion.norm_char_unit _ u
    have hprod (s : Multiset (Ideal O)) (hs : ∀ P ∈ s, ‖localRowValue z P‖ = 1) :
        ‖(s.map (localRowValue z)).prod‖ = 1 := by
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons P s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, norm_mul,
          hs P (Multiset.mem_cons_self _ _), ih (fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ)),
          one_mul]
    have hn : ‖idealRowHom z D‖ = 1 := by
      change ‖if D = 0 then 0 else ((normalizedFactors D).map (localRowValue z)).prod‖ = 1
      rw [ite_eq_right hD.1]
      exact hprod _ hlocal
    rw [hn]
    norm_num
  · rw [ite_eq_right hcop]
    have hproper : D ⊔ Ideal.span {z} ≠ ⊤ := fun e => hcop (Ideal.isCoprime_iff_sup_eq.mpr e)
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hproper
    have hd : D ≤ P := le_sup_left.trans hle
    have hp0 : P ≠ 0 := by
      intro hp0
      rw [hp0] at hd
      exact hD.1 (le_bot_iff.mp hd)
    have hz : z ∈ P := (Ideal.span_singleton_le_iff_mem P).mp (le_sup_right.trans hle)
    rw [idealRowHom_zero_of_dvd z (Ideal.prime_of_isPrime hp0 hP.isPrime)
      (Ideal.dvd_iff_le.mpr hd) hz, zero_mul]

/-- A common factor can be removed from any two sextic ideal rows. -/
theorem idealRowHom_mul_common_pair (D A B : Ideal O) (hD : Supported D) (z : O) :
    idealRowHom z (D * A) * star (idealRowHom z (D * B)) =
      (if IsCoprime D (Ideal.span {z}) then 1 else 0) *
        (idealRowHom z A * star (idealRowHom z B)) := by
  rw [← idealRowHom_mul_star D hD z, map_mul, map_mul, star_mul]
  ring

/-- Only the squarefree divisors of the common factor carry nonzero Möbius coefficients. -/
theorem ideal_coprime_mask_mobius (D : Ideal O) (hD : D ≠ ⊥) (z : O) :
    (if IsCoprime D (Ideal.span {z}) then (1 : ℂ) else 0) =
      ∑ E ∈ (idealDivisors D).filter (fun E => z ∈ E), (moebius E : ℂ) := by
  have hC : D ⊔ Ideal.span {z} ≠ ⊥ :=
    fun h => hD (le_bot_iff.mp (le_sup_left.trans_eq h))
  have hfilters : (idealDivisors D).filter (fun E => z ∈ E) =
      idealDivisors (D ⊔ Ideal.span {z}) := by
    ext E
    simp only [Finset.mem_filter, mem_idealDivisors hD, mem_idealDivisors hC,
      Ideal.dvd_iff_le, ← Ideal.span_singleton_le_iff_mem, sup_le_iff]
  rw [hfilters, sum_moebius_divisors _ hC]
  by_cases h : IsCoprime D (Ideal.span {z})
  · simp [h, h.sup_eq]
  · have h' : D ⊔ Ideal.span {z} ≠ ⊤ := fun he => h (Ideal.isCoprime_iff_sup_eq.mpr he)
    simp [h, h']

theorem idealRowHom_mul_common_pair_mobius (D A B : Ideal O) (hD : Supported D) (z : O) :
    idealRowHom z (D * A) * star (idealRowHom z (D * B)) =
      ∑ E ∈ (idealDivisors D).filter (fun E => z ∈ E),
        (moebius E : ℂ) * (idealRowHom z A * star (idealRowHom z B)) := by
  rw [idealRowHom_mul_common_pair D A B hD z, ideal_coprime_mask_mobius D hD.1 z,
    Finset.sum_mul]

/-- The ideal gcd can be removed with relatively prime remaining ideal factors. -/
theorem idealRowHom_gcd_pair_mobius (I J : Ideal O) (hI : Supported I) :
    ∃ A B : Ideal O, I = (I ⊔ J) * A ∧ J = (I ⊔ J) * B ∧ IsCoprime A B ∧
      ∀ z : O, idealRowHom z I * star (idealRowHom z J) =
        ∑ E ∈ (idealDivisors (I ⊔ J)).filter (fun E => z ∈ E),
          (moebius E : ℂ) * (idealRowHom z A * star (idealRowHom z B)) := by
  let D := I ⊔ J
  have hD0 : D ≠ 0 := fun h => hI.1 (le_bot_iff.mp (le_sup_left.trans_eq h))
  have hDI : D ∣ I := Ideal.dvd_iff_le.mpr le_sup_left
  have hD : Supported D := by
    refine ⟨hD0, fun P hP => hI.2 P ?_⟩
    exact Multiset.mem_of_le ((dvd_iff_normalizedFactors_le_normalizedFactors hD0 hI.1).mp hDI) hP
  obtain ⟨A, hA⟩ := hDI
  obtain ⟨B, hB⟩ := Ideal.dvd_iff_le.mpr (show J ≤ D from le_sup_right)
  have heq : D * (A ⊔ B) = D * 1 := by
    rw [Ideal.mul_sup, ← hA, ← hB, mul_one]
  have hc : IsCoprime A B := Ideal.isCoprime_iff_sup_eq.mpr
    (by simpa only [Ideal.one_eq_top] using mul_left_cancel₀ hD0 heq)
  refine ⟨A, B, hA, hB, hc, fun z => ?_⟩
  calc
    _ = idealRowHom z (D * A) * star (idealRowHom z (D * B)) :=
      congrArg₂ (fun (U V : Ideal O) => idealRowHom z U * star (idealRowHom z V)) hA hB
    _ = _ := idealRowHom_mul_common_pair_mobius D A B hD z

end GoldbachSexticIdealPair

#print axioms GoldbachSexticIdealPair.idealRowHom_mul_common_pair_mobius
#print axioms GoldbachSexticIdealPair.idealRowHom_gcd_pair_mobius


namespace GoldbachSexticCrossedDualPhase

open OAI OAI.ActualEisensteinCubic
open OAI.CanonicalQuadraticSieve hiding O
open OAI.CanonicalRowCompletion
open OAI.QuadraticAllOddCRT (quadraticRaySign)
open OAI.ActualEisensteinCoordinates (residue)
open OAI.CompletedGauss (primaryGenerator primaryGenerator_spec)
open OAI.IdealMobiusDivisorSum (idealDivisors)
open UniqueFactorizationMonoid (moebius)
open scoped BigOperators Classical

/-- Both reciprocity signs use only Eisenstein coordinates modulo four. -/
def crossedRayPhase (aStar aSharp bStar bSharp : EisensteinEPrimaryPhase.Coord) : ℂ :=
  (quadraticRaySign aSharp bStar : ℂ) * star (quadraticRaySign bSharp aStar : ℂ)

noncomputable def crossedIdealPhase (Astar Asharp Bstar Bsharp : Ideal O) : ℂ :=
  crossedRayPhase (residue (primaryGenerator Astar)) (residue (primaryGenerator Asharp))
    (residue (primaryGenerator Bstar)) (residue (primaryGenerator Bsharp))

private theorem norm_quadratic_ray_sign {a b : EisensteinEPrimaryPhase.Coord}
    (ha : EisensteinEPrimaryPhase.odd a) (hb : EisensteinEPrimaryPhase.odd b) :
    ‖(quadraticRaySign a b : ℂ)‖ = 1 := by
  rw [quadraticRaySign, ite_eq_left ⟨ha, hb⟩]
  split_ifs <;> norm_num

theorem norm_crossed_ideal_phase (Astar Asharp Bstar Bsharp : Ideal O)
    (hAstar : Supported Astar) (hAsharp : Supported Asharp)
    (hBstar : Supported Bstar) (hBsharp : Supported Bsharp) :
    ‖crossedIdealPhase Astar Asharp Bstar Bsharp‖ = 1 := by
  have hodd (I : Ideal O) (hI : Supported I) :
      EisensteinEPrimaryPhase.odd (residue (primaryGenerator I)) := by
    apply supported_residue_odd
    rwa [(primaryGenerator_spec I (supported_primaryGenerator_ne_zero I hI)).1]
  rw [crossedIdealPhase, crossedRayPhase, norm_mul, norm_star,
    norm_quadratic_ray_sign (hodd Asharp hAsharp) (hodd Bstar hBstar),
    norm_quadratic_ray_sign (hodd Bsharp hBsharp) (hodd Astar hAstar), one_mul]

/-- After sextic reciprocity each starred factor has the opposite sharp generator
    in its argument. The two sharp row factors stay evaluated at the dual row. -/
theorem crossed_dual_ideal_reciprocity (Astar Asharp Bstar Bsharp : Ideal O)
    (hAstar : Supported Astar) (hAsharp : Supported Asharp)
    (hBstar : Supported Bstar) (hBsharp : Supported Bsharp) (h : O) :
    idealRowHom (primaryGenerator Bstar) Asharp *
        star (idealRowHom (primaryGenerator Astar) Bsharp) *
        star (idealRowHom h (Astar * Asharp)) * idealRowHom h (Bstar * Bsharp) =
      crossedIdealPhase Astar Asharp Bstar Bsharp *
        star (idealRowHom (primaryGenerator Bsharp * h) Astar) *
        idealRowHom (primaryGenerator Asharp * h) Bstar *
        star (idealRowHom h Asharp) * idealRowHom h Bsharp := by
  rw [idealRowHom_ideal_reciprocity Asharp Bstar hAsharp hBstar,
    idealRowHom_ideal_reciprocity Bsharp Astar hBsharp hAstar]
  simp only [map_mul, idealRowHom_argument_mul, star_mul,
    crossedIdealPhase, crossedRayPhase, sexticReciprocityPhase]
  ring

noncomputable def commonCrossedRowFactor (D : Ideal O) (a b h : O) : ℂ :=
  star (idealRowHom (b * h) D) * idealRowHom (a * h) D

theorem norm_common_crossed_row_factor (D : Ideal O) (a b h : O) :
    ‖commonCrossedRowFactor D a b h‖ ≤ 1 := by
  rw [commonCrossedRowFactor, norm_mul, norm_star]
  exact (mul_le_mul (idealRowHom_norm _ _) (idealRowHom_norm _ _) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul 1)

theorem norm_fixed_common_crossed_phase (D : Ideal O) (a b : O) :
    ‖star (idealRowHom b D) * idealRowHom a D‖ ≤ 1 := by
  simpa only [commonCrossedRowFactor, mul_one] using norm_common_crossed_row_factor D a b 1

/-- A common factor can be placed into one explicit row multiplier. -/
theorem crossed_dual_common_factor (Astar Asharp Bstar Bsharp D A B : Ideal O)
    (hAstar : Supported Astar) (hAsharp : Supported Asharp)
    (hBstar : Supported Bstar) (hBsharp : Supported Bsharp)
    (hA : Astar = D * A) (hB : Bstar = D * B) (h : O) :
    idealRowHom (primaryGenerator Bstar) Asharp *
        star (idealRowHom (primaryGenerator Astar) Bsharp) *
        star (idealRowHom h (Astar * Asharp)) * idealRowHom h (Bstar * Bsharp) =
      crossedIdealPhase Astar Asharp Bstar Bsharp *
        commonCrossedRowFactor D (primaryGenerator Asharp) (primaryGenerator Bsharp) h *
        star (idealRowHom (primaryGenerator Bsharp * h) A) *
        idealRowHom (primaryGenerator Asharp * h) B *
        star (idealRowHom h Asharp) * idealRowHom h Bsharp := by
  rw [crossed_dual_ideal_reciprocity Astar Asharp Bstar Bsharp hAstar hAsharp hBstar hBsharp]
  have hleft : idealRowHom (primaryGenerator Bsharp * h) Astar =
      idealRowHom (primaryGenerator Bsharp * h) D * idealRowHom (primaryGenerator Bsharp * h) A :=
    congrArg (idealRowHom (primaryGenerator Bsharp * h)) hA |>.trans (map_mul _ _ _)
  have hright : idealRowHom (primaryGenerator Asharp * h) Bstar =
      idealRowHom (primaryGenerator Asharp * h) D * idealRowHom (primaryGenerator Asharp * h) B :=
    congrArg (idealRowHom (primaryGenerator Asharp * h)) hB |>.trans (map_mul _ _ _)
  rw [hleft, hright, commonCrossedRowFactor, star_mul]
  ring

/-- The common factor is a fixed crossed phase times a finite Möbius mask on `h`. -/
theorem common_crossed_row_factor_mobius (D : Ideal O) (hD : Supported D) (a b h : O) :
    commonCrossedRowFactor D a b h =
      (star (idealRowHom b D) * idealRowHom a D) *
        ∑ E ∈ (idealDivisors D).filter (fun E => h ∈ E), (moebius E : ℂ) := by
  rw [← GoldbachSexticIdealPair.ideal_coprime_mask_mobius D hD.1 h,
    ← GoldbachSexticIdealPair.idealRowHom_mul_star D hD h]
  simp only [commonCrossedRowFactor, idealRowHom_argument_mul, star_mul]
  ring

end GoldbachSexticCrossedDualPhase

#print axioms GoldbachSexticCrossedDualPhase.crossed_dual_ideal_reciprocity
#print axioms GoldbachSexticCrossedDualPhase.crossed_dual_common_factor
#print axioms GoldbachSexticCrossedDualPhase.common_crossed_row_factor_mobius
#print axioms GoldbachSexticCrossedDualPhase.norm_crossed_ideal_phase
#print axioms GoldbachSexticCrossedDualPhase.norm_fixed_common_crossed_phase

/-!
# The finite completed sextic energy, grouped by the common ideal

Replay after `tooling/GbSexticIdealPair.lean` with the additional import
`OAI.NumberTheory.DirichletL.PrimeRows.IdealGenerators`.
-/

namespace GoldbachSexticGcdEnergy
open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion
open OAI.CanonicalQuadraticSieve hiding O
open OAI.IdealMobiusDivisorSum hiding O
open GoldbachSexticIdealPair UniqueFactorizationMonoid
open OAI.EisensteinEmbedding hiding O
open OAI.ConcreteTraceCRT
open scoped BigOperators Classical

noncomputable section
local notation "Id" => Ideal O

/-- The same coefficients occur on the original side and in the expanded energy. -/
def energy (rows : Finset O) (cols : Finset Id) (w : O → ℝ) (coeff : Id → ℂ) : ℝ :=
  ∑ z ∈ rows, w z * ‖∑ I ∈ cols, coeff I * idealRowHom z I‖ ^ 2

def kernel (rows : Finset O) (w : O → ℝ) (I J : Id) : ℂ :=
  ∑ z ∈ rows, (w z : ℂ) * (idealRowHom z I * star (idealRowHom z J))

def pairContribution (rows : Finset O) (w : O → ℝ) (coeff : Id → ℂ) (p : Id × Id) : ℂ :=
  (coeff p.1 * star (coeff p.2)) * kernel rows w p.1 p.2

def diagonal (rows : Finset O) (cols : Finset Id) (w : O → ℝ) (coeff : Id → ℂ) : ℝ :=
  ∑ I ∈ cols, ‖coeff I‖ ^ 2 * ∑ z ∈ rows.filter (fun z => IsCoprime I (Ideal.span {z})), w z

/-- In the inclusion order on ideals, the sum of ideals is their divisor gcd. -/
def pairGcd (p : Id × Id) : Id := p.1 ⊔ p.2

def gcdIndices (cols : Finset Id) : Finset Id := cols.offDiag.image pairGcd

def gcdFiber (cols : Finset Id) (D : Id) : Finset (Id × Id) :=
  cols.offDiag.filter (fun p => pairGcd p = D)

theorem gcdFiber_dvd {cols : Finset Id} {D : Id} {p : Id × Id} (hp : p ∈ gcdFiber cols D) :
    p.1 ∈ cols ∧ p.2 ∈ cols ∧ p.1 ≠ p.2 ∧ D ∣ p.1 ∧ D ∣ p.2 := by
  obtain ⟨hof, heq⟩ := Finset.mem_filter.mp hp
  obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hof
  refine ⟨h1, h2, hne, ?_, ?_⟩
  · rw [← heq]
    exact Ideal.dvd_iff_le.mpr le_sup_left
  · rw [← heq]
    exact Ideal.dvd_iff_le.mpr le_sup_right

private theorem mul_star_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  change z * starRingEnd ℂ z = _
  rw [Complex.mul_conj']
  push_cast
  rfl

private theorem energy_eq_re_sum_pairs (rows : Finset O) (cols : Finset Id)
    (w : O → ℝ) (coeff : Id → ℂ) :
    energy rows cols w coeff = (∑ p ∈ cols ×ˢ cols, pairContribution rows w coeff p).re := by
  let x (z : O) (I : Id) := coeff I * idealRowHom z I
  have h (z : O) :
      ∑ p ∈ cols ×ˢ cols, x z p.1 * star (x z p.2) =
        (∑ I ∈ cols, x z I) * star (∑ I ∈ cols, x z I) := by
    rw [Finset.sum_product, star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro I _
    rw [Finset.mul_sum]
  calc
    _ = ∑ z ∈ rows, ((w z : ℂ) * ∑ p ∈ cols ×ˢ cols, x z p.1 * star (x z p.2)).re := by
      apply Finset.sum_congr rfl
      intro z _
      rw [h z, mul_star_eq_ofReal_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
    _ = _ := by
      change (∑ z ∈ rows, Complex.reAddGroupHom
        ((w z : ℂ) * ∑ p ∈ cols ×ˢ cols, x z p.1 * star (x z p.2))) = _
      rw [← map_sum]
      apply congrArg Complex.reAddGroupHom
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [pairContribution, kernel, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      simp only [x, star_mul]
      ring

private theorem pairContribution_diag (rows : Finset O) (w : O → ℝ) (coeff : Id → ℂ)
    (I : Id) (hI : Supported I) :
    (pairContribution rows w coeff (I, I)).re =
      ‖coeff I‖ ^ 2 * ∑ z ∈ rows.filter (fun z => IsCoprime I (Ideal.span {z})), w z := by
  have hk : kernel rows w I I =
      ((∑ z ∈ rows.filter (fun z => IsCoprime I (Ideal.span {z})), w z : ℝ) : ℂ) := by
    rw [kernel, Finset.sum_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro z _
    rw [idealRowHom_mul_star I hI z]
    by_cases hz : IsCoprime I (Ideal.span {z}) <;> simp [hz]
  rw [pairContribution, hk, mul_star_eq_ofReal_norm_sq, ← Complex.ofReal_mul,
    Complex.ofReal_re]

/-- The finite square splits into the real diagonal and the gcd fibers of
the off-diagonal. Each off-diagonal pair is counted exactly once. -/
theorem energy_eq_diagonal_add_gcd (rows : Finset O) (cols : Finset Id)
    (w : O → ℝ) (coeff : Id → ℂ) (hcols : ∀ I ∈ cols, Supported I) :
    energy rows cols w coeff = diagonal rows cols w coeff +
      (∑ D ∈ gcdIndices cols, ∑ p ∈ gcdFiber cols D, pairContribution rows w coeff p).re := by
  have hgroup : (∑ D ∈ gcdIndices cols, ∑ p ∈ gcdFiber cols D, pairContribution rows w coeff p) =
      ∑ p ∈ cols.offDiag, pairContribution rows w coeff p :=
    Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem pairGcd hp) _
  rw [energy_eq_re_sum_pairs, ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag cols),
    Complex.add_re, hgroup]
  congr 1
  rw [Finset.diag, Finset.sum_map]
  change Complex.reAddGroupHom (∑ I ∈ cols, pairContribution rows w coeff (I, I)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun I hI => pairContribution_diag rows w coeff I (hcols I hI))

theorem diagonal_nonneg (rows : Finset O) (cols : Finset Id) (w : O → ℝ) (coeff : Id → ℂ)
    (hw : ∀ z ∈ rows, 0 ≤ w z) : 0 ≤ diagonal rows cols w coeff := by
  apply Finset.sum_nonneg
  intro I _
  apply mul_nonneg (sq_nonneg _)
  exact Finset.sum_nonneg (fun z hz => hw z (Finset.mem_filter.mp hz).1)

theorem diagonal_le (rows : Finset O) (cols : Finset Id) (w : O → ℝ) (coeff : Id → ℂ)
    (hw : ∀ z ∈ rows, 0 ≤ w z) (A : ℝ) (hA : ∑ z ∈ rows, w z ≤ A) :
    diagonal rows cols w coeff ≤ A * ∑ I ∈ cols, ‖coeff I‖ ^ 2 := by
  rw [diagonal, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro I _
  rw [mul_comm A]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun z hz _ => hw z hz)).trans hA

/-- A mass bound for the row weights gives the diagonal bound with the
unmodified coefficient norm, and a grouped off-diagonal remainder. -/
theorem energy_le_mass_add_gcd_norms (rows : Finset O) (cols : Finset Id) (w : O → ℝ)
    (coeff : Id → ℂ) (hcols : ∀ I ∈ cols, Supported I) (hw : ∀ z ∈ rows, 0 ≤ w z)
    (A : ℝ) (hA : ∑ z ∈ rows, w z ≤ A) :
    energy rows cols w coeff ≤ A * (∑ I ∈ cols, ‖coeff I‖ ^ 2) +
      ∑ D ∈ gcdIndices cols, ‖∑ p ∈ gcdFiber cols D, pairContribution rows w coeff p‖ := by
  rw [energy_eq_diagonal_add_gcd rows cols w coeff hcols]
  apply add_le_add (diagonal_le rows cols w coeff hw A hA)
  change Complex.reAddGroupHom (∑ D ∈ gcdIndices cols, _) ≤ _
  rw [map_sum]
  exact Finset.sum_le_sum (fun _ _ => Complex.re_le_norm _)

private theorem pairGcd_dvd_left (I J : Id) : (I ⊔ J) ∣ I :=
  Ideal.dvd_iff_le.mpr le_sup_left

/-- The residual ideal after dividing the first ideal by the exact gcd. -/
def gcdQuot (I J : Id) : Id := (pairGcd_dvd_left I J).choose

theorem gcd_mul_gcdQuot (I J : Id) : (I ⊔ J) * gcdQuot I J = I :=
  ((pairGcd_dvd_left I J).choose_spec).symm

theorem gcdQuot_dvd (I J : Id) : gcdQuot I J ∣ I :=
  ⟨I ⊔ J, by rw [mul_comm, gcd_mul_gcdQuot]⟩

theorem gcdQuot_supported (I J : Id) (hI : Supported I) : Supported (gcdQuot I J) := by
  have h : Supported ((I ⊔ J) * gcdQuot I J) := by rwa [gcd_mul_gcdQuot I J]
  exact ((supported_mul_iff _ _).mp h).2

theorem gcd_supported (I J : Id) (hI : Supported I) : Supported (I ⊔ J) := by
  have h : Supported ((I ⊔ J) * gcdQuot I J) := by rwa [gcd_mul_gcdQuot I J]
  exact ((supported_mul_iff _ _).mp h).1

theorem gcdQuot_coprime (I J : Id) (hI : Supported I) :
    IsCoprime (gcdQuot I J) (gcdQuot J I) := by
  let D := I ⊔ J
  have hD : D ≠ 0 := (gcd_supported I J hI).1
  have hR : D * gcdQuot J I = J := by simpa only [sup_comm] using gcd_mul_gcdQuot J I
  have heq : D * (gcdQuot I J ⊔ gcdQuot J I) = D * 1 := by
    rw [Ideal.mul_sup, show D * gcdQuot I J = I from gcd_mul_gcdQuot I J, hR, mul_one]
  exact Ideal.isCoprime_iff_sup_eq.mpr (by
    simpa only [Ideal.one_eq_top] using mul_left_cancel₀ hD heq)

theorem row_pair_gcd_mobius (I J : Id) (hI : Supported I) (z : O) :
    idealRowHom z I * star (idealRowHom z J) =
      ∑ E ∈ (idealDivisors (I ⊔ J)).filter (fun E => z ∈ E),
        (moebius E : ℂ) * (idealRowHom z (gcdQuot I J) * star (idealRowHom z (gcdQuot J I))) := by
  let D := I ⊔ J
  have hL : D * gcdQuot I J = I := gcd_mul_gcdQuot I J
  have hR : D * gcdQuot J I = J := by simpa only [sup_comm] using gcd_mul_gcdQuot J I
  calc
    _ = idealRowHom z (D * gcdQuot I J) * star (idealRowHom z (D * gcdQuot J I)) :=
      congrArg₂ (fun (U V : Id) => idealRowHom z U * star (idealRowHom z V)) hL.symm hR.symm
    _ = _ := idealRowHom_mul_common_pair_mobius D _ _ (gcd_supported I J hI) z

/-- Each finite kernel in a common-ideal group is a Möbius sum of kernels
for coprime residual ideals, restricted to the corresponding sublattices. -/
theorem kernel_eq_mobius_coprime (rows : Finset O) (w : O → ℝ) (I J : Id) (hI : Supported I) :
    kernel rows w I J = ∑ E ∈ idealDivisors (I ⊔ J), (moebius E : ℂ) *
      kernel (rows.filter (fun z => z ∈ E)) w (gcdQuot I J) (gcdQuot J I) := by
  simp_rw [kernel, row_pair_gcd_mobius I J hI, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro E _
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z ∈ E <;> simp [hz, mul_left_comm]



/-- The signed off-diagonal in the original energy, with the actual common
ideal fibers and the Möbius weights on their coprime residual kernels. -/
theorem energy_eq_diagonal_add_gcd_mobius (rows : Finset O) (cols : Finset Id)
    (w : O → ℝ) (coeff : Id → ℂ) (hcols : ∀ I ∈ cols, Supported I) :
    energy rows cols w coeff = diagonal rows cols w coeff +
      (∑ D ∈ gcdIndices cols, ∑ p ∈ gcdFiber cols D,
        (coeff p.1 * star (coeff p.2)) *
          ∑ E ∈ idealDivisors D, (moebius E : ℂ) *
            kernel (rows.filter (fun z => z ∈ E)) w
              (gcdQuot p.1 p.2) (gcdQuot p.2 p.1)).re := by
  rw [energy_eq_diagonal_add_gcd rows cols w coeff hcols]
  apply congrArg (fun z : ℂ => diagonal rows cols w coeff + z.re)
  apply Finset.sum_congr rfl
  intro D _
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hOff, hD⟩ := Finset.mem_filter.mp hp
  have hI := hcols _ (Finset.mem_offDiag.mp hOff).1
  change p.1 ⊔ p.2 = D at hD
  rw [pairContribution, kernel_eq_mobius_coprime rows w p.1 p.2 hI, hD]


/-- Columns divisible by `D`, indexed by their quotient by `D`. -/
def residualCols (cols : Finset Id) (D : Id) : Finset Id :=
  (cols.filter (fun I => D ∣ I)).image (fun I => gcdQuot I D)

theorem mem_residualCols (cols : Finset Id) (D A : Id) (hD : D ≠ 0) :
    A ∈ residualCols cols D ↔ D * A ∈ cols := by
  constructor
  · intro hA
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hic, hid⟩ := Finset.mem_filter.mp hI
    have hmul := gcd_mul_gcdQuot I D
    rw [sup_eq_right.mpr (Ideal.dvd_iff_le.mp hid)] at hmul
    rwa [hmul]
  · intro hA
    refine Finset.mem_image.mpr ⟨D * A, Finset.mem_filter.mpr ⟨hA, dvd_mul_right _ _⟩, ?_⟩
    have hmul := gcd_mul_gcdQuot (D * A) D
    rw [sup_eq_right.mpr Ideal.mul_le_left] at hmul
    exact mul_left_cancel₀ hD hmul

def residualPairs (cols : Finset Id) (D : Id) : Finset (Id × Id) :=
  (residualCols cols D).offDiag.filter (fun p => IsCoprime p.1 p.2)

private def multiplyPair (D : Id) (hD : D ≠ 0) : (Id × Id) ↪ (Id × Id) where
  toFun p := (D * p.1, D * p.2)
  inj' _a _b hab := Prod.ext (mul_left_cancel₀ hD (congrArg Prod.fst hab))
    (mul_left_cancel₀ hD (congrArg Prod.snd hab))

private theorem gcdFiber_eq_map_residual (cols : Finset Id) (D : Id) (hD : D ≠ 0)
    (hcols : ∀ I ∈ cols, Supported I) :
    gcdFiber cols D = (residualPairs cols D).map (multiplyPair D hD) := by
  ext p
  constructor
  · intro hp
    obtain ⟨hof, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hof
    change p.1 ⊔ p.2 = D at he
    have hL := gcd_mul_gcdQuot p.1 p.2
    have hR := gcd_mul_gcdQuot p.2 p.1
    rw [he] at hL
    rw [sup_comm p.2 p.1, he] at hR
    refine Finset.mem_map.mpr ⟨(gcdQuot p.1 p.2, gcdQuot p.2 p.1), ?_, Prod.ext hL hR⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_offDiag.mpr ⟨?_, ?_, ?_⟩, gcdQuot_coprime _ _ (hcols p.1 h1)⟩
    · apply (mem_residualCols cols D _ hD).mpr
      rwa [hL]
    · apply (mem_residualCols cols D _ hD).mpr
      rwa [hR]
    · intro h
      exact hne (hL.symm.trans ((congrArg (fun A : Id => D * A) h).trans hR))
  · intro hp
    obtain ⟨q, hq, heq⟩ := Finset.mem_map.mp hp
    subst p
    obtain ⟨hof, hc⟩ := Finset.mem_filter.mp hq
    obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hof
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_offDiag.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · exact (mem_residualCols cols D _ hD).mp h1
    · exact (mem_residualCols cols D _ hD).mp h2
    · exact fun h => hne (mul_left_cancel₀ hD h)
    · change (D * q.1) ⊔ (D * q.2) = D
      rw [← Ideal.mul_sup, hc.sup_eq, ← Ideal.one_eq_top, mul_one]

theorem sum_gcdFiber_eq_sum_residual {V : Type*} [AddCommMonoid V]
    (cols : Finset Id) (D : Id) (hD : D ≠ 0) (hcols : ∀ I ∈ cols, Supported I)
    (f : Id × Id → V) :
    (∑ p ∈ gcdFiber cols D, f p) = ∑ p ∈ residualPairs cols D, f (D * p.1, D * p.2) := by
  rw [gcdFiber_eq_map_residual cols D hD hcols, Finset.sum_map]
  rfl

theorem gcdIndices_supported (cols : Finset Id) (hcols : ∀ I ∈ cols, Supported I)
    (D : Id) (hD : D ∈ gcdIndices cols) : Supported D := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hD
  exact gcd_supported p.1 p.2 (hcols p.1 (Finset.mem_offDiag.mp hp).1)

theorem gcdQuot_mul_common (D A B : Id) (hD : D ≠ 0) (hAB : IsCoprime A B) :
    gcdQuot (D * A) (D * B) = A := by
  have he := gcd_mul_gcdQuot (D * A) (D * B)
  rw [← Ideal.mul_sup, hAB.sup_eq, ← Ideal.one_eq_top, mul_one] at he
  exact mul_left_cancel₀ hD he

/-- For a fixed common ideal the coefficient on a residual pair is
`coeff (D * A) * star (coeff (D * B))` and the residual ideals are coprime. -/
theorem energy_eq_diagonal_add_residual_mobius (rows : Finset O) (cols : Finset Id)
    (w : O → ℝ) (coeff : Id → ℂ) (hcols : ∀ I ∈ cols, Supported I) :
    energy rows cols w coeff = diagonal rows cols w coeff +
      (∑ D ∈ gcdIndices cols, ∑ p ∈ residualPairs cols D,
        (coeff (D * p.1) * star (coeff (D * p.2))) *
          ∑ E ∈ idealDivisors D, (moebius E : ℂ) *
            kernel (rows.filter (fun z => z ∈ E)) w p.1 p.2).re := by
  rw [energy_eq_diagonal_add_gcd_mobius rows cols w coeff hcols]
  apply congrArg (fun z : ℂ => diagonal rows cols w coeff + z.re)
  apply Finset.sum_congr rfl
  intro D hD
  have hD0 := (gcdIndices_supported cols hcols D hD).1
  rw [sum_gcdFiber_eq_sum_residual cols D hD0 hcols]
  apply Finset.sum_congr rfl
  intro p hp
  have hc := (Finset.mem_filter.mp hp).2
  rw [gcdQuot_mul_common _ _ _ hD0 hc, gcdQuot_mul_common _ _ _ hD0 hc.symm]

/-- Removing the common ideal and applying Möbius inversion sends each divisor
restriction to a dilation of the radial weight at its principal generator. -/
theorem tsum_gcd_pair_mobius_dilations (I J : Id) (hI : Supported I) (W : ℝ → ℂ) (scale : ℝ)
    (hf : Summable (fun z : O => (idealRowHom z (gcdQuot I J) * star (idealRowHom z (gcdQuot J I))) *
      W (‖eisEmbedding z‖ ^ 2 / scale))) :
    (∑' z : O, (idealRowHom z I * star (idealRowHom z J)) * W (‖eisEmbedding z‖ ^ 2 / scale)) =
      ∑ E ∈ idealDivisors (I ⊔ J),
        let d := OAI.ConcretePrimeRowBridge.idealGenerator E
        (moebius E : ℂ) * ((idealRowHom d (gcdQuot I J) * star (idealRowHom d (gcdQuot J I))) *
          ∑' z : O, (idealRowHom z (gcdQuot I J) * star (idealRowHom z (gcdQuot J I))) *
            W (‖eisEmbedding z‖ ^ 2 / (scale / ‖eisEmbedding d‖ ^ 2))) := by
  let A := gcdQuot I J
  let B := gcdQuot J I
  let f (z : O) := (idealRowHom z A * star (idealRowHom z B)) * W (‖eisEmbedding z‖ ^ 2 / scale)
  have hterm (z : O) :
      (idealRowHom z I * star (idealRowHom z J)) * W (‖eisEmbedding z‖ ^ 2 / scale) =
        ∑ E ∈ idealDivisors (I ⊔ J), (moebius E : ℂ) * (if z ∈ E then f z else 0) := by
    rw [row_pair_gcd_mobius I J hI, Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro E _
    by_cases hz : z ∈ E
    · simp only [hz, ite_true, f, A, B, mul_assoc]
    · simp only [hz, ite_false, mul_zero]
  have hs (E : Id) : Summable (fun z : O => (moebius E : ℂ) * (if z ∈ E then f z else 0)) := by
    have hi := (show Summable f from hf).indicator (E : Set O)
    simpa only [Set.indicator_apply, SetLike.mem_coe] using hi.mul_left (moebius E : ℂ)
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun E _ => hs E)]
  apply Finset.sum_congr rfl
  intro E hE
  have hD : I ⊔ J ≠ ⊥ := (gcd_supported I J hI).1
  obtain ⟨Q, hQ⟩ := (mem_idealDivisors hD).mp hE
  have hE0 : E ≠ ⊥ := by
    intro h
    apply hD
    change I ⊔ J = 0
    rw [hQ, show E = 0 from h, zero_mul]
  let d := OAI.ConcretePrimeRowBridge.idealGenerator E
  rw [tsum_mul_left, OAI.ConcretePrimeRowBridge.tsum_ideal_eq_tsum_generator E hE0 f]
  have hdil (z : O) : f (d * z) =
      (idealRowHom d A * star (idealRowHom d B)) *
        ((idealRowHom z A * star (idealRowHom z B)) *
          W (‖eisEmbedding z‖ ^ 2 / (scale / ‖eisEmbedding d‖ ^ 2))) := by
    have hscale : ‖eisEmbedding (d * z)‖ ^ 2 / scale =
         ‖eisEmbedding z‖ ^ 2 / (scale / ‖eisEmbedding d‖ ^ 2) := by
      rw [map_mul, norm_mul, mul_pow, div_div_eq_mul_div, mul_comm (‖eisEmbedding d‖ ^ 2)]
    dsimp only [f]
    rw [hscale, idealRowHom_argument_mul, idealRowHom_argument_mul, star_mul]
    ring
  change (moebius E : ℂ) * (∑' z : O, f (d * z)) = _
  simp_rw [hdil]
  rw [tsum_mul_left]

end
end GoldbachSexticGcdEnergy

#print axioms GoldbachSexticGcdEnergy.energy_eq_diagonal_add_gcd
#print axioms GoldbachSexticGcdEnergy.energy_le_mass_add_gcd_norms
#print axioms GoldbachSexticGcdEnergy.kernel_eq_mobius_coprime
#print axioms GoldbachSexticGcdEnergy.gcdQuot_coprime
#print axioms GoldbachSexticGcdEnergy.tsum_gcd_pair_mobius_dilations
#print axioms GoldbachSexticGcdEnergy.energy_eq_diagonal_add_gcd_mobius
#print axioms GoldbachSexticGcdEnergy.energy_eq_diagonal_add_residual_mobius

/-!
# Absorbing common ideal and Möbius divisor shifts in the finite sextic energy

Replay after `GbSexticIdealPair.lean` and `FiniteSexticGcdEnergy.lean`.
Additional upstream imports are `PrimeRows.IdealGenerators`,
`QuadraticSieve.CoefficientCancellation` and `Mellin.SixthPowerAverage`.
-/

namespace GoldbachSexticDivisorAssembly
open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion
open OAI.CanonicalQuadraticSieve hiding O
open OAI.IdealMobiusDivisorSum hiding O
open OAI.ConcretePrimeRowBridge hiding O
open OAI.EisensteinEmbedding hiding O
open OAI.ConcreteTraceCRT
open GoldbachSexticGcdEnergy UniqueFactorizationMonoid
open scoped BigOperators Classical

noncomputable section
local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

def disk (X : ℝ) : Finset O := rowNormDisk ⌊X⌋₊

def radialWeight (W : ℝ → ℝ) (X : ℝ) (z : O) : ℝ :=
  W (‖eisEmbedding z‖ ^ 2 / X)

def coprimeOffDiagonal (W : ℝ → ℝ) (X : ℝ) (cols : Finset Id) (coeff : Id → ℂ) : ℂ :=
  ∑ p ∈ cols.offDiag.filter (fun p => IsCoprime p.1 p.2),
    pairContribution (disk X) (radialWeight W X) coeff p

def dilatedCoeff (coeff : Id → ℂ) (D E : Id) (U : Id) : ℂ :=
  coeff (D * U) * idealRowHom (idealGenerator E) U

def coeffMass (cols : Finset Id) (coeff : Id → ℂ) : ℝ :=
  ∑ I ∈ cols, ‖coeff I‖ ^ 2

def residueMass (cols : Finset Id) (coeff : Id → ℂ) (D : Id) : ℝ :=
  coeffMass (residualCols cols D) (fun U => coeff (D * U))

private theorem norm_pos_of_ne_zero (I : Id) (hI : I ≠ 0) : 0 < N[I] := by
  exact_mod_cast Nat.pos_iff_ne_zero.mpr (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h))

private theorem one_le_norm_of_ne_zero (I : Id) (hI : I ≠ 0) : 1 ≤ N[I] := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h))

private theorem divisor_ne_zero {D E : Id} (hD : D ≠ 0) (hE : E ∈ idealDivisors D) :
    E ≠ 0 := by
  obtain ⟨Q, hQ⟩ := (mem_idealDivisors hD).mp hE
  intro h0
  apply hD
  rw [hQ, h0, zero_mul]

private theorem mem_disk {X : ℝ} (hX : 0 ≤ X) (z : O) :
    z ∈ disk X ↔ 0 < N[Ideal.span {z}] ∧ N[Ideal.span {z}] ≤ X := by
  rw [disk, mem_rowNormDisk, Nat.le_floor_iff hX, Nat.cast_pos]

private theorem norm_dilation (E : Id) (z : O) :
    N[Ideal.span {idealGenerator E * z}] = N[E] * N[Ideal.span {z}] := by
  rw [← Ideal.span_singleton_mul_span_singleton, span_idealGenerator, map_mul, Nat.cast_mul]

private def dilateEmbedding (E : Id) (hE : E ≠ 0) : O ↪ O :=
  ⟨fun z => idealGenerator E * z, mul_right_injective₀ (idealGenerator_ne_zero E hE)⟩

theorem disk_filter_ideal_eq_dilation (X : ℝ) (hX : 0 ≤ X) (E : Id) (hE : E ≠ 0) :
    (disk X).filter (fun z => z ∈ E) = (disk (X / N[E])).map (dilateEmbedding E hE) := by
  have hN := norm_pos_of_ne_zero E hE
  have hm (z : O) : idealGenerator E * z ∈ disk X ↔ z ∈ disk (X / N[E]) := by
    rw [mem_disk hX, mem_disk (div_nonneg hX hN.le), norm_dilation,
      mul_pos_iff_of_pos_left hN, le_div_iff₀ hN, mul_comm (N[E]) (N[Ideal.span {z}])]
  ext z
  constructor
  · intro hz
    obtain ⟨hz, hze⟩ := Finset.mem_filter.mp hz
    rw [← span_idealGenerator E, Ideal.mem_span_singleton] at hze
    obtain ⟨u, hu⟩ := hze
    refine Finset.mem_map.mpr ⟨u, ?_, hu.symm⟩
    exact (hm u).mp (hu ▸ hz)
  · intro hz
    obtain ⟨u, hu, heq⟩ := Finset.mem_map.mp hz
    subst z
    refine Finset.mem_filter.mpr ⟨(hm u).mpr hu, ?_⟩
    change idealGenerator E * u ∈ E
    have hmem : idealGenerator E * u ∈ (Ideal.span {idealGenerator E} : Id) :=
      Ideal.mem_span_singleton.mpr ⟨u, rfl⟩
    rwa [span_idealGenerator E] at hmem

theorem kernel_radial_dilate (W : ℝ → ℝ) (X : ℝ) (hX : 0 ≤ X)
    (E U V : Id) (hE : E ≠ 0) :
    kernel ((disk X).filter (fun z => z ∈ E)) (radialWeight W X) U V =
      (idealRowHom (idealGenerator E) U * star (idealRowHom (idealGenerator E) V)) *
        kernel (disk (X / N[E])) (radialWeight W (X / N[E])) U V := by
  rw [disk_filter_ideal_eq_dilation X hX E hE, kernel, Finset.sum_map, kernel, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  change (radialWeight W X (idealGenerator E * z) : ℂ) *
    (idealRowHom (idealGenerator E * z) U * star (idealRowHom (idealGenerator E * z) V)) = _
  have harg : ‖eisEmbedding (idealGenerator E * z)‖ ^ 2 / X =
      ‖eisEmbedding z‖ ^ 2 / (X / N[E]) := by
    rw [eisEmbedding_norm_sq_eq_absNorm_span, eisEmbedding_norm_sq_eq_absNorm_span,
      norm_dilation, div_div_eq_mul_div, mul_comm (N[E])]
  simp only [radialWeight, harg, idealRowHom_argument_mul, star_mul]
  ring

theorem residualCols_norm_le (cols : Finset Id) (B : ℝ) (D U : Id)
    (hD : D ≠ 0) (hU : U ∈ residualCols cols D)
    (hB : ∀ I ∈ cols, N[I] ≤ B) : N[U] ≤ B / N[D] := by
  apply (le_div_iff₀ (norm_pos_of_ne_zero D hD)).mpr
  have h := hB (D * U) ((mem_residualCols cols D U hD).mp hU)
  rwa [map_mul, Nat.cast_mul, mul_comm] at h

theorem residueMass_eq_filter (cols : Finset Id) (coeff : Id → ℂ) (D : Id) (hD : D ≠ 0) :
    residueMass cols coeff D = ∑ I ∈ cols.filter (fun I => D ∣ I), ‖coeff I‖ ^ 2 := by
  unfold residueMass coeffMass
  refine Finset.sum_bij (fun U _ => D * U) ?_ ?_ ?_ ?_
  · intro U hU
    exact Finset.mem_filter.mpr ⟨(mem_residualCols cols D U hD).mp hU, dvd_mul_right _ _⟩
  · intro U _ V _ hUV
    exact mul_left_cancel₀ hD hUV
  · intro I hI
    obtain ⟨hcol, D', heq⟩ := Finset.mem_filter.mp hI
    exact ⟨D', (mem_residualCols cols D D' hD).mpr (heq ▸ hcol), heq.symm⟩
  · intro U _
    rfl

theorem dilatedCoeff_mass_le (cols : Finset Id) (coeff : Id → ℂ) (D E : Id) :
    coeffMass (residualCols cols D) (dilatedCoeff coeff D E) ≤ residueMass cols coeff D := by
  apply Finset.sum_le_sum
  intro U _
  rw [dilatedCoeff, norm_mul]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_le_of_le_one_right (norm_nonneg _) (idealRowHom_norm _ _)) 2

theorem residueMass_divisors_le (cols : Finset Id) (coeff : Id → ℂ)
    (hcols : ∀ I ∈ cols, Supported I) :
    (∑ D ∈ gcdIndices cols, ∑ _E ∈ idealDivisors D, residueMass cols coeff D) ≤
      ∑ I ∈ cols, ((idealDivisors I).card : ℝ) ^ 2 * ‖coeff I‖ ^ 2 := by
  have hm (D : Id) (hD : D ∈ gcdIndices cols) :
      (∑ _E ∈ idealDivisors D, residueMass cols coeff D) =
        ∑ I ∈ cols, if D ∣ I then ((idealDivisors D).card : ℝ) * ‖coeff I‖ ^ 2 else 0 := by
    rw [Finset.sum_const, nsmul_eq_mul, residueMass_eq_filter _ _ _ (gcdIndices_supported cols hcols D hD).1,
      Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I _
    by_cases hi : D ∣ I <;> simp [hi]
  calc
    _ = ∑ D ∈ gcdIndices cols, ∑ I ∈ cols,
          if D ∣ I then ((idealDivisors D).card : ℝ) * ‖coeff I‖ ^ 2 else 0 :=
      Finset.sum_congr rfl hm
    _ = ∑ I ∈ cols, ∑ D ∈ gcdIndices cols,
          if D ∣ I then ((idealDivisors D).card : ℝ) * ‖coeff I‖ ^ 2 else 0 :=
      Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro I hI
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hI0 := (hcols I hI).1
      have hsub : (gcdIndices cols).filter (fun D => D ∣ I) ⊆ idealDivisors I :=
        fun D hD => (mem_idealDivisors hI0).mpr (Finset.mem_filter.mp hD).2
      calc
        _ ≤ ∑ _D ∈ (gcdIndices cols).filter (fun D => D ∣ I), ((idealDivisors I).card : ℝ) := by
          apply Finset.sum_le_sum
          intro D hD
          have hdiv := (Finset.mem_filter.mp hD).2
          have hD0 := (gcdIndices_supported cols hcols D (Finset.mem_filter.mp hD).1).1
          exact_mod_cast Finset.card_le_card
            (fun E hE => (mem_idealDivisors hI0).mpr (((mem_idealDivisors hD0).mp hE).trans hdiv))
        _ ≤ ∑ _D ∈ idealDivisors I, ((idealDivisors I).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, pow_two]

theorem residueMass_divisors_small_power (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (cols : Finset Id) (coeff : Id → ℂ) (B : ℝ),
      (∀ I ∈ cols, Supported I) → (∀ I ∈ cols, N[I] ≤ B) →
      (∑ D ∈ gcdIndices cols, ∑ _E ∈ idealDivisors D, residueMass cols coeff D) ≤
        C * B ^ ε * coeffMass cols coeff := by
  obtain ⟨C, hC, hb⟩ := OAI.IdealDivisorBound.ideal_divisor_small_power (ε / 2) (by positivity)
  refine ⟨C ^ 2, by positivity, fun cols coeff B hcols hB => ?_⟩
  apply (residueMass_divisors_le cols coeff hcols).trans
  rw [coeffMass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro I hI
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hnon : 0 ≤ N[I] := Nat.cast_nonneg _
  calc
    _ ≤ (C * (N[I]) ^ (ε / 2)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hb I (hcols I hI).1) 2
    _ = C ^ 2 * (N[I]) ^ ε := by
      rw [mul_pow, ← Real.rpow_mul_natCast hnon]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnon (hB I hI) hε.le) (sq_nonneg _)


/-- The exact finite energy with all common-ideal and divisor shifts exposed. -/
theorem energy_eq_diagonal_add_shifted (W : ℝ → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (cols : Finset Id) (coeff : Id → ℂ) (hcols : ∀ I ∈ cols, Supported I) :
    energy (disk A) cols (radialWeight W A) coeff =
      diagonal (disk A) cols (radialWeight W A) coeff +
        (∑ D ∈ gcdIndices cols, ∑ E ∈ idealDivisors D,
          (moebius E : ℂ) * coprimeOffDiagonal W (A / N[E]) (residualCols cols D)
            (dilatedCoeff coeff D E)).re := by
  rw [energy_eq_diagonal_add_residual_mobius _ _ _ _ hcols]
  apply congrArg (fun z : ℂ => diagonal (disk A) cols (radialWeight W A) coeff + z.re)
  apply Finset.sum_congr rfl
  intro D hD
  have hD0 := (gcdIndices_supported cols hcols D hD).1
  have hrp : residualPairs cols D =
      (residualCols cols D).offDiag.filter (fun p => IsCoprime p.1 p.2) := rfl
  simp only [coprimeOffDiagonal, ← hrp, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro E hE
  apply Finset.sum_congr rfl
  intro p _
  rw [kernel_radial_dilate W A hA E p.1 p.2 (divisor_ne_zero hD0 hE)]
  simp only [pairContribution, dilatedCoeff, star_mul]
  ring

/-- The only analytic hypothesis in the global assembly. The row and column
caps are allowed to take their actual values after division by ideal norms. -/
def CoprimePoissonBound (W : ℝ → ℝ) (A B K : ℝ) : Prop :=
  ∀ (X Y : ℝ), 0 < X → X ≤ A → 0 < Y → Y ≤ B →
    ∀ (cols : Finset Id), (∀ I ∈ cols, Supported I) →
      (∀ I ∈ cols, ∀ P : Id, (normalizedFactors I).count P < 6) →
      (∀ I ∈ cols, N[I] ≤ Y) → ∀ coeff : Id → ℂ,
      ‖coprimeOffDiagonal W X cols coeff‖ ≤ K * coeffMass cols coeff


/-- A callback proved only for caps at least one also suffices. When a cap
is smaller than one, the corresponding nonzero row or column set is empty. -/
theorem coprimePoissonBound_of_one_le (W : ℝ → ℝ) (A B K : ℝ) (hK : 0 ≤ K)
    (hPoisson : ∀ (X Y : ℝ), 1 ≤ X → X ≤ A → 1 ≤ Y → Y ≤ B →
      ∀ (cols : Finset Id), (∀ I ∈ cols, Supported I) →
        (∀ I ∈ cols, ∀ P : Id, (normalizedFactors I).count P < 6) →
        (∀ I ∈ cols, N[I] ≤ Y) → ∀ coeff : Id → ℂ,
        ‖coprimeOffDiagonal W X cols coeff‖ ≤ K * coeffMass cols coeff) :
    CoprimePoissonBound W A B K := by
  intro X Y hX hXA hY hYB cols hs hf hcap coeff
  by_cases hX1 : 1 ≤ X
  · by_cases hY1 : 1 ≤ Y
    · exact hPoisson X Y hX1 hXA hY1 hYB cols hs hf hcap coeff
    · have hempty : cols = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro I hI
        exact hY1 ((one_le_norm_of_ne_zero I (hs I hI).1).trans (hcap I hI))
      subst cols
      simp [coprimeOffDiagonal, coeffMass]
  · have hfloor : ⌊X⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_not_ge hX1)
    have hempty : disk X = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      rw [disk, hfloor, mem_rowNormDisk] at hz
      exact (not_lt_of_ge hz.2) hz.1
    have hzero : coprimeOffDiagonal W X cols coeff = 0 := by
      simp [coprimeOffDiagonal, pairContribution, kernel, hempty]
    rw [hzero, norm_zero]
    exact mul_nonneg hK (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem energy_le_with_residue_mass (W : ℝ → ℝ) (A B K Cw : ℝ)
    (hA : 1 ≤ A) (hB : 0 < B) (hK : 0 ≤ K)
    (hW : ∀ t : ℝ, 0 ≤ W t ∧ W t ≤ Cw)
    (cols : Finset Id) (coeff : Id → ℂ)
    (hcols : ∀ I ∈ cols, Supported I)
    (hfree : ∀ I ∈ cols, ∀ P : Id, (normalizedFactors I).count P < 6)
    (hcap : ∀ I ∈ cols, N[I] ≤ B) (hPoisson : CoprimePoissonBound W A B K) :
    energy (disk A) cols (radialWeight W A) coeff ≤
      (128 * A * Cw) * coeffMass cols coeff +
        K * ∑ D ∈ gcdIndices cols, ∑ _E ∈ idealDivisors D, residueMass cols coeff D := by
  have hA0 := zero_le_one.trans hA
  have hApos := zero_lt_one.trans_le hA
  have hCw := (hW 0).1.trans (hW 0).2
  have hcard : ((disk A).card : ℝ) ≤ 128 * A :=
    SixthPowerAverage.averagingRows_card A hA
  have hmass : (∑ z ∈ disk A, radialWeight W A z) ≤ 128 * A * Cw := by
    calc
      _ ≤ ∑ _z ∈ disk A, Cw := Finset.sum_le_sum (fun z _ => (hW _).2)
      _ = ((disk A).card : ℝ) * Cw := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hCw
  rw [energy_eq_diagonal_add_shifted W A hA0 cols coeff hcols]
  apply add_le_add (diagonal_le _ _ _ _ (fun z _ => (hW _).1) _ hmass)
  calc
    _ ≤ ∑ D ∈ gcdIndices cols,
        ‖∑ E ∈ idealDivisors D, (moebius E : ℂ) *
          coprimeOffDiagonal W (A / N[E]) (residualCols cols D) (dilatedCoeff coeff D E)‖ :=
      (Complex.re_le_norm _).trans (norm_sum_le _ _)
    _ ≤ ∑ D ∈ gcdIndices cols, ∑ E ∈ idealDivisors D, K * residueMass cols coeff D := by
      apply Finset.sum_le_sum
      intro D hD
      have hD0 := (gcdIndices_supported cols hcols D hD).1
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro E hE
      have hE0 := divisor_ne_zero hD0 hE
      have hloc (U : Id) (hU : U ∈ residualCols cols D) : D * U ∈ cols :=
        (mem_residualCols cols D U hD0).mp hU
      have hs (U : Id) (hU : U ∈ residualCols cols D) : Supported U :=
        ((supported_mul_iff D U).mp (hcols _ (hloc U hU))).2
      have hf (U : Id) (hU : U ∈ residualCols cols D) (P : Id) :
          (normalizedFactors U).count P < 6 := by
        have hd : U ∣ D * U := ⟨D, mul_comm D U⟩
        have hle := (dvd_iff_normalizedFactors_le_normalizedFactors (hs U hU).1
          (hcols _ (hloc U hU)).1).mp hd
        exact (Multiset.le_iff_count.mp hle P).trans_lt (hfree _ (hloc U hU) P)
      have hLocal := hPoisson (A / N[E]) (B / N[D])
        (div_pos hApos (norm_pos_of_ne_zero E hE0))
        (div_le_self hA0 (one_le_norm_of_ne_zero E hE0))
        (div_pos hB (norm_pos_of_ne_zero D hD0))
        (div_le_self hB.le (one_le_norm_of_ne_zero D hD0))
        (residualCols cols D) hs hf (fun U hU => residualCols_norm_le cols B D U hD0 hU hcap)
        (dilatedCoeff coeff D E)
      rw [norm_mul]
      calc
        _ ≤ ‖coprimeOffDiagonal W (A / N[E]) (residualCols cols D)
              (dilatedCoeff coeff D E)‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (QuadraticInitialBound.norm_ideal_moebius_le_one E)
        _ ≤ _ := hLocal.trans (mul_le_mul_of_nonneg_left (dilatedCoeff_mass_le cols coeff D E) hK)
    _ = _ := by simp only [Finset.mul_sum]

/-- From a uniform coprime Poisson callback to the global finite energy. The
factor `B ^ ε` comes from counting ordered divisor chains in each original column. -/
theorem energy_le_of_coprimePoissonBound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : ℝ → ℝ) (A B K Cw : ℝ),
      1 ≤ A → 0 < B → 0 ≤ K → (∀ t : ℝ, 0 ≤ W t ∧ W t ≤ Cw) →
      ∀ (cols : Finset Id) (coeff : Id → ℂ),
      (∀ I ∈ cols, Supported I) →
      (∀ I ∈ cols, ∀ P : Id, (normalizedFactors I).count P < 6) →
      (∀ I ∈ cols, N[I] ≤ B) → CoprimePoissonBound W A B K →
      energy (disk A) cols (radialWeight W A) coeff ≤
        (128 * A * Cw + K * C * B ^ ε) * coeffMass cols coeff := by
  obtain ⟨C, hC, hc⟩ := residueMass_divisors_small_power ε hε
  refine ⟨C, hC, fun W A B K Cw hA hB hK hW cols coeff hcols hfree hcap hPoisson => ?_⟩
  apply (energy_le_with_residue_mass W A B K Cw hA hB hK hW cols coeff hcols hfree hcap hPoisson).trans
  calc
    _ ≤ (128 * A * Cw) * coeffMass cols coeff + K * (C * B ^ ε * coeffMass cols coeff) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hc cols coeff B hcols hcap) hK)
    _ = _ := by ring

end
end GoldbachSexticDivisorAssembly

#print axioms GoldbachSexticDivisorAssembly.kernel_radial_dilate
#print axioms GoldbachSexticDivisorAssembly.residueMass_eq_filter
#print axioms GoldbachSexticDivisorAssembly.residueMass_divisors_small_power
#print axioms GoldbachSexticDivisorAssembly.energy_eq_diagonal_add_shifted
#print axioms GoldbachSexticDivisorAssembly.energy_le_of_coprimePoissonBound
#print axioms GoldbachSexticDivisorAssembly.coprimePoissonBound_of_one_le

/-!
# Removing radical coprimality by a finite Möbius sum

Replay after the audited radical Gauss and finite gcd-energy fragments.
-/

namespace GoldbachSexticRadicalReindex
open OAI OAI.ActualEisensteinCubic
open OAI.CanonicalQuadraticSieve hiding O
open OAI.IdealMobiusDivisorSum hiding O
open OAI.DisjointSexticGauss GoldbachSexticGcdEnergy UniqueFactorizationMonoid
open scoped BigOperators Classical

noncomputable section
local notation "Id" => Ideal O

/-- The three arguments of a reindexed column are its excess, the shared
Möbius divisor, and the quotient of its radical by that divisor. -/
abbrev RadicalHandle := Id × Id × Id

def handleRadical (h : RadicalHandle) : Id := h.2.1 * h.2.2

def restore (h : RadicalHandle) : Id := handleRadical h * h.1

def radicalHandle (r A : Id) : RadicalHandle := (radicalExcess A, r, gcdQuot A.radical r)

def handleCols (cols : Finset Id) (r : Id) : Finset RadicalHandle :=
  (cols.filter (fun A => r ∣ A.radical)).image (radicalHandle r)

def radicalDivisorPool (cols : Finset Id) : Finset Id :=
  cols.biUnion (fun A => idealDivisors A.radical)

def sharedRadicalDivisors (left right : Finset Id) : Finset Id :=
  radicalDivisorPool left ∩ radicalDivisorPool right

theorem isCoprime_radicals_iff (A B : Id) :
    IsCoprime A.radical B.radical ↔ IsCoprime A B := by
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.isCoprime_iff_sup_eq,
    ← Ideal.radical_eq_top (I := A.radical ⊔ B.radical), ← Ideal.radical_sup,
    Ideal.radical_eq_top]

private theorem radical_ne_zero (A : Id) (hA : Supported A) : A.radical ≠ 0 :=
  fun h => hA.1 (le_bot_iff.mp (Ideal.le_radical.trans_eq h))

private theorem radical_excess_mul (A : Id) (hA : Supported A) :
    A.radical * radicalExcess A = A := by
  rw [← primaryRadical_span A hA, primaryRadical_mul_excess A hA]

theorem radicalHandle_radical (r A : Id) (hr : r ∣ A.radical) :
    handleRadical (radicalHandle r A) = A.radical := by
  have h := gcd_mul_gcdQuot A.radical r
  rw [sup_eq_right.mpr (Ideal.dvd_iff_le.mp hr)] at h
  exact h

theorem restore_radicalHandle (r A : Id) (hA : Supported A) (hr : r ∣ A.radical) :
    restore (radicalHandle r A) = A := by
  rw [restore, radicalHandle_radical r A hr]
  exact radical_excess_mul A hA

theorem handleCols_spec {cols : Finset Id} {r : Id} {h : RadicalHandle}
    (hcols : ∀ A ∈ cols, Supported A) (hh : h ∈ handleCols cols r) :
    restore h ∈ cols ∧ h.2.1 = r ∧
      radicalExcess (restore h) = h.1 ∧ (restore h).radical = handleRadical h := by
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hh
  obtain ⟨hc, hr⟩ := Finset.mem_filter.mp hA
  rw [restore_radicalHandle r A (hcols A hc) hr]
  exact ⟨hc, rfl, rfl, (radicalHandle_radical r A hr).symm⟩


/-- Both new radical factors are supported and squarefree. Their supports
are disjoint because their product is the original squarefree radical. -/
theorem handleCols_supported_squarefree {cols : Finset Id} {r : Id} {h : RadicalHandle}
    (hcols : ∀ A ∈ cols, Supported A) (hh : h ∈ handleCols cols r) :
    Supported h.1 ∧ Supported r ∧ Supported h.2.2 ∧
      Squarefree r ∧ Squarefree h.2.2 ∧ IsCoprime r h.2.2 := by
  obtain ⟨hm, hr, hx, hrad⟩ := handleCols_spec hcols hh
  have hs := hcols (restore h) hm
  have hprod : (restore h).radical = r * h.2.2 := by simpa only [handleRadical, hr] using hrad
  have hd : Supported (r * h.2.2) := by
    rw [← hprod, ← primaryRadical_span (restore h) hs]
    exact primaryRadical_supported (restore h) hs
  have hS : Squarefree (r * h.2.2) := by
    rw [← hprod, ← primaryRadical_span (restore h) hs]
    exact primaryRadical_squarefree (restore h) hs
  have hpair := (supported_mul_iff _ _).mp hd
  have hsf := squarefree_mul_iff.mp hS
  refine ⟨hx ▸ radicalExcess_supported (restore h) hs, hpair.1, hpair.2, hsf.2.1, hsf.2.2, ?_⟩
  apply Ideal.isCoprime_iff_gcd.mpr
  simpa only [Ideal.one_eq_top] using Ideal.isUnit_iff.mp
    (hsf.1 (GCDMonoid.gcd_dvd_left r h.2.2) (GCDMonoid.gcd_dvd_right r h.2.2))

private theorem radicalHandle_injOn (cols : Finset Id) (hcols : ∀ A ∈ cols, Supported A)
    (r : Id) :
    Set.InjOn (radicalHandle r) ↑(cols.filter (fun A => r ∣ A.radical)) := by
  intro A hA B hB heq
  change A ∈ cols.filter _ at hA
  change B ∈ cols.filter _ at hB
  have ha := Finset.mem_filter.mp hA
  have hb := Finset.mem_filter.mp hB
  exact (restore_radicalHandle r A (hcols A ha.1) ha.2).symm.trans
    ((congrArg restore heq).trans (restore_radicalHandle r B (hcols B hb.1) hb.2))

/-- The original coefficient mass is preserved exactly on the supported
columns whose radicals are divisible by the chosen common divisor. -/
theorem handleCols_coeff_mass (cols : Finset Id) (hcols : ∀ A ∈ cols, Supported A)
    (r : Id) (coeff : Id → ℂ) :
    (∑ h ∈ handleCols cols r, ‖coeff (restore h)‖ ^ 2) =
      ∑ A ∈ cols.filter (fun A => r ∣ A.radical), ‖coeff A‖ ^ 2 := by
  rw [handleCols, Finset.sum_image (radicalHandle_injOn cols hcols r)]
  apply Finset.sum_congr rfl
  intro A hA
  have ha := Finset.mem_filter.mp hA
  rw [restore_radicalHandle r A (hcols A ha.1) ha.2]

private theorem gcd_radical_ne_zero (A B : Id) (hA : Supported A) :
    A.radical ⊔ B.radical ≠ 0 :=
  fun h => radical_ne_zero A hA (le_bot_iff.mp (le_sup_left.trans_eq h))

private theorem sharedRadicalDivisors_pair (left right : Finset Id) (A B : Id)
    (ha : A ∈ left) (hb : B ∈ right) (hA : Supported A) (hB : Supported B) :
    (sharedRadicalDivisors left right).filter (fun r => r ∣ A.radical ∧ r ∣ B.radical) =
      idealDivisors (A.radical ⊔ B.radical) := by
  have hG := gcd_radical_ne_zero A B hA
  have hdvd (r : Id) : r ∣ A.radical ⊔ B.radical ↔ r ∣ A.radical ∧ r ∣ B.radical := by
    simp only [Ideal.dvd_iff_le, sup_le_iff]
  ext r
  constructor
  · intro h
    exact (mem_idealDivisors hG).mpr ((hdvd r).mpr (Finset.mem_filter.mp h).2)
  · intro h
    have hr := (hdvd r).mp ((mem_idealDivisors hG).mp h)
    refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨?_, ?_⟩, hr⟩
    · exact Finset.mem_biUnion.mpr ⟨A, ha, (mem_idealDivisors (radical_ne_zero A hA)).mpr hr.1⟩
    · exact Finset.mem_biUnion.mpr ⟨B, hb, (mem_idealDivisors (radical_ne_zero B hB)).mpr hr.2⟩

theorem radical_coprime_indicator_mobius (left right : Finset Id) (A B : Id)
    (ha : A ∈ left) (hb : B ∈ right) (hA : Supported A) (hB : Supported B) :
    (if IsCoprime A.radical B.radical then (1 : ℂ) else 0) =
      ∑ r ∈ (sharedRadicalDivisors left right).filter (fun r => r ∣ A.radical ∧ r ∣ B.radical),
        (moebius r : ℂ) := by
  rw [sharedRadicalDivisors_pair left right A B ha hb hA hB,
    sum_moebius_divisors _ (gcd_radical_ne_zero A B hA), Ideal.isCoprime_iff_sup_eq]
  by_cases h : A.radical ⊔ B.radical = ⊤ <;> simp [h]

/-- The finite Möbius expansion for any kernel; both side filters remain exact. -/
theorem sum_radical_coprime_eq_mobius (left right : Finset Id)
    (hleft : ∀ A ∈ left, Supported A) (hright : ∀ B ∈ right, Supported B)
    (K : Id → Id → ℂ) :
    (∑ A ∈ left, ∑ B ∈ right, if IsCoprime A.radical B.radical then K A B else 0) =
      ∑ r ∈ sharedRadicalDivisors left right, (moebius r : ℂ) *
        ∑ A ∈ left.filter (fun A => r ∣ A.radical),
          ∑ B ∈ right.filter (fun B => r ∣ B.radical), K A B := by
  let term (r A B : Id) :=
    if r ∣ A.radical ∧ r ∣ B.radical then (moebius r : ℂ) * K A B else 0
  have hexpand (A : Id) (hA : A ∈ left) (B : Id) (hB : B ∈ right) :
      (if IsCoprime A.radical B.radical then K A B else 0) =
        ∑ r ∈ sharedRadicalDivisors left right, term r A B := by
    have h := radical_coprime_indicator_mobius left right A B hA hB (hleft A hA) (hright B hB)
    calc
      _ = (if IsCoprime A.radical B.radical then (1 : ℂ) else 0) * K A B := by
        by_cases hc : IsCoprime A.radical B.radical <;> simp [hc]
      _ = _ := by
        rw [h, Finset.sum_mul, Finset.sum_filter]
  calc
    _ = ∑ A ∈ left, ∑ B ∈ right, ∑ r ∈ sharedRadicalDivisors left right, term r A B :=
      Finset.sum_congr rfl (fun A hA => Finset.sum_congr rfl (fun B hB => hexpand A hA B hB))
    _ = ∑ A ∈ left, ∑ r ∈ sharedRadicalDivisors left right, ∑ B ∈ right, term r A B :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ r ∈ sharedRadicalDivisors left right, ∑ A ∈ left, ∑ B ∈ right, term r A B :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro A _
      by_cases hrA : r ∣ A.radical
      · rw [ite_eq_left hrA, Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro B _
        by_cases hrB : r ∣ B.radical <;> simp [term, hrA, hrB]
      · simp [term, hrA]

/-- An arbitrary kernel on the two canonical excess/radical decompositions
can be evaluated on the Möbius reindexed columns. Each coefficient is
evaluated at the original ideal recovered by multiplying the three labels. -/
theorem crossed_sum_eq_mobius_handles (left right : Finset Id)
    (hleft : ∀ A ∈ left, Supported A) (hright : ∀ B ∈ right, Supported B)
    (leftCoeff rightCoeff : Id → ℂ) (F : Id × Id → Id × Id → ℂ) :
    (∑ A ∈ left, ∑ B ∈ right,
      if IsCoprime A.radical B.radical then
        (leftCoeff A * star (rightCoeff B)) * F (radicalExcess A, A.radical) (radicalExcess B, B.radical)
      else 0) =
      ∑ r ∈ sharedRadicalDivisors left right, (moebius r : ℂ) *
        ∑ a ∈ handleCols left r, ∑ b ∈ handleCols right r,
          (leftCoeff (restore a) * star (rightCoeff (restore b))) *
            F (a.1, handleRadical a) (b.1, handleRadical b) := by
  rw [sum_radical_coprime_eq_mobius left right hleft hright]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  rw [handleCols, Finset.sum_image (radicalHandle_injOn left hleft r)]
  apply Finset.sum_congr rfl
  intro A hA
  have ha := Finset.mem_filter.mp hA
  rw [handleCols, Finset.sum_image (radicalHandle_injOn right hright r)]
  apply Finset.sum_congr rfl
  intro B hB
  have hb := Finset.mem_filter.mp hB
  rw [restore_radicalHandle r A (hleft A ha.1) ha.2, restore_radicalHandle r B (hright B hb.1) hb.2,
    radicalHandle_radical r A ha.2, radicalHandle_radical r B hb.2]
  rfl


/-- The off-diagonal form with actual ideal coprimality. The original
off-diagonal restriction is read on the recovered labels. -/
theorem crossed_offDiag_sum_eq_mobius_handles (left right : Finset Id)
    (hleft : ∀ A ∈ left, Supported A) (hright : ∀ B ∈ right, Supported B)
    (leftCoeff rightCoeff : Id → ℂ) (F : Id × Id → Id × Id → ℂ) :
    (∑ A ∈ left, ∑ B ∈ right,
      if IsCoprime A B ∧ A ≠ B then
        (leftCoeff A * star (rightCoeff B)) * F (radicalExcess A, A.radical) (radicalExcess B, B.radical)
      else 0) =
      ∑ r ∈ sharedRadicalDivisors left right, (moebius r : ℂ) *
        ∑ a ∈ handleCols left r, ∑ b ∈ handleCols right r,
          if restore a ≠ restore b then
            (leftCoeff (restore a) * star (rightCoeff (restore b))) *
              F (a.1, handleRadical a) (b.1, handleRadical b)
          else 0 := by
  let F' (x y : Id × Id) := if x.2 * x.1 ≠ y.2 * y.1 then F x y else 0
  have hf := crossed_sum_eq_mobius_handles left right hleft hright leftCoeff rightCoeff F'
  calc
    _ = ∑ A ∈ left, ∑ B ∈ right,
          if IsCoprime A.radical B.radical then
            (leftCoeff A * star (rightCoeff B)) * F' (radicalExcess A, A.radical) (radicalExcess B, B.radical)
          else 0 := by
      apply Finset.sum_congr rfl
      intro A hA
      apply Finset.sum_congr rfl
      intro B hB
      simp only [isCoprime_radicals_iff, F', radical_excess_mul A (hleft A hA),
        radical_excess_mul B (hright B hB)]
      by_cases hc : IsCoprime A B <;> by_cases hd : A ≠ B <;> simp [hc, hd]
    _ = _ := by
      rw [hf]
      apply Finset.sum_congr rfl
      intro r _
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      change _ * (if restore a ≠ restore b then _ else 0) = _
      by_cases h : restore a ≠ restore b <;> simp [h]


/-- In the coprime sum the unit pair is the only diagonal. -/
theorem sum_coprime_offDiag_add_unit (left right : Finset Id) (K : Id → Id → ℂ) :
    (∑ A ∈ left, ∑ B ∈ right, if IsCoprime A B ∧ A ≠ B then K A B else 0) +
      (if (⊤ : Id) ∈ left ∧ (⊤ : Id) ∈ right then K ⊤ ⊤ else 0) =
      ∑ A ∈ left, ∑ B ∈ right, if IsCoprime A B then K A B else 0 := by
  have hp (A B : Id) :
      (if IsCoprime A B ∧ A ≠ B then K A B else 0) +
        (if A = ⊤ ∧ B = ⊤ then K A B else 0) = (if IsCoprime A B then K A B else 0) := by
    by_cases he : A = B
    · subst B
      simp [Ideal.isCoprime_iff_sup_eq]
    · have hn : ¬ (A = ⊤ ∧ B = ⊤) := fun h => he (h.1.trans h.2.symm)
      simp [he, hn]
  have hunit :
      (∑ A ∈ left, ∑ B ∈ right, if A = ⊤ ∧ B = ⊤ then K A B else 0) =
        if (⊤ : Id) ∈ left ∧ (⊤ : Id) ∈ right then K ⊤ ⊤ else 0 := by
    calc
      _ = ∑ A ∈ left, if A = ⊤ then ∑ B ∈ right, if B = ⊤ then K A B else 0 else 0 := by
        apply Finset.sum_congr rfl
        intro A _
        by_cases he : A = ⊤ <;> simp [he]
      _ = _ := by
        simp only [Finset.sum_ite_eq']
        split_ifs <;> simp_all
  rw [← hunit, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A _
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun B _ => hp A B)

/-- With the explicit unit diagonal added, the off-diagonal crossed sum has
only independent left and right restrictions after the Möbius expansion. -/
theorem crossed_offDiag_add_unit_eq_mobius_handles (left right : Finset Id)
    (hleft : ∀ A ∈ left, Supported A) (hright : ∀ B ∈ right, Supported B)
    (leftCoeff rightCoeff : Id → ℂ) (F : Id × Id → Id × Id → ℂ) :
    let K (A B : Id) :=
      (leftCoeff A * star (rightCoeff B)) * F (radicalExcess A, A.radical) (radicalExcess B, B.radical)
    (∑ A ∈ left, ∑ B ∈ right, if IsCoprime A B ∧ A ≠ B then K A B else 0) +
        (if (⊤ : Id) ∈ left ∧ (⊤ : Id) ∈ right then K ⊤ ⊤ else 0) =
      ∑ r ∈ sharedRadicalDivisors left right, (moebius r : ℂ) *
        ∑ a ∈ handleCols left r, ∑ b ∈ handleCols right r,
          (leftCoeff (restore a) * star (rightCoeff (restore b))) *
            F (a.1, handleRadical a) (b.1, handleRadical b) := by
  let K (A B : Id) :=
    (leftCoeff A * star (rightCoeff B)) * F (radicalExcess A, A.radical) (radicalExcess B, B.radical)
  change (∑ A ∈ left, ∑ B ∈ right, if IsCoprime A B ∧ A ≠ B then K A B else 0) +
    (if (⊤ : Id) ∈ left ∧ (⊤ : Id) ∈ right then K ⊤ ⊤ else 0) = _
  rw [sum_coprime_offDiag_add_unit left right K]
  simpa only [isCoprime_radicals_iff] using crossed_sum_eq_mobius_handles left right hleft hright
    leftCoeff rightCoeff F

end
end GoldbachSexticRadicalReindex

#print axioms GoldbachSexticRadicalReindex.crossed_sum_eq_mobius_handles
#print axioms GoldbachSexticRadicalReindex.handleCols_spec
#print axioms GoldbachSexticRadicalReindex.handleCols_coeff_mass
#print axioms GoldbachSexticRadicalReindex.handleCols_supported_squarefree
#print axioms GoldbachSexticRadicalReindex.crossed_offDiag_sum_eq_mobius_handles
#print axioms GoldbachSexticRadicalReindex.crossed_offDiag_add_unit_eq_mobius_handles


namespace GoldbachSexticPoissonDyads

open Set

theorem ratio_mem_Icc {s x : ℝ} (hs : 0 < s) (hx : x ∈ Icc s (2 * s)) :
    x / s ∈ Icc (1 : ℝ) 2 := by
  exact ⟨(le_div_iff₀ hs).2 (by simpa only [one_mul] using hx.1),
    (div_le_iff₀ hs).2 hx.2⟩

theorem radical_window {B P p b r : ℝ} (hB : 0 < B) (hP : 0 < P)
    (hp : p ∈ Icc P (2 * P)) (hb : b ∈ Icc B (2 * B)) (hprod : b = p * r) :
    r ∈ Icc (B / (2 * P)) (2 * B / P) := by
  have hp0 := hP.trans_le hp.1
  have hr : 0 < r := by
    have hb0 := hB.trans_le hb.1
    rw [hprod] at hb0
    exact pos_of_mul_pos_right hb0 hp0.le
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 2 * P)).2
    calc
      B ≤ p * r := hprod ▸ hb.1
      _ ≤ 2 * P * r := mul_le_mul_of_nonneg_right hp.2 hr.le
      _ = r * (2 * P) := mul_comm _ _
  · apply (le_div_iff₀ hP).2
    calc
      r * P ≤ r * p := mul_le_mul_of_nonneg_left hp.1 hr.le
      _ = b := by rw [mul_comm, ← hprod]
      _ ≤ 2 * B := hb.2

theorem inverse_sqrt_twist_norm_sq (u : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ‖u / ((Real.sqrt r : ℝ) : ℂ)‖ ^ 2 = ‖u‖ ^ 2 / r := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r),
    div_pow, Real.sq_sqrt hr]

/-- The unit-phase twist for the radical has squared norm at most `2 * P / B`. -/
theorem inverse_sqrt_twist_norm_sq_le {B P p b r : ℝ} (hB : 0 < B) (hP : 0 < P)
    (hp : p ∈ Icc P (2 * P)) (hb : b ∈ Icc B (2 * B)) (hprod : b = p * r)
    {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖u / ((Real.sqrt r : ℝ) : ℂ)‖ ^ 2 ≤ 2 * P / B := by
  have hwin := radical_window hB hP hp hb hprod
  have hbase : 0 < B / (2 * P) := by positivity
  have hr := hbase.trans_le hwin.1
  rw [inverse_sqrt_twist_norm_sq u hr.le]
  calc
    ‖u‖ ^ 2 / r ≤ 1 / r := by
      apply div_le_div_of_nonneg_right _ hr.le
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hu (2 : ℕ)
    _ ≤ 1 / (B / (2 * P)) := one_div_le_one_div_of_le hbase hwin.1
    _ = _ := by rw [one_div_div]

theorem combined_row_window {P K p h : ℝ} (hP : 0 < P) (hK : 0 < K)
    (hp : p ∈ Icc P (2 * P)) (hh : h ∈ Icc K (2 * K)) :
    p * h ∈ Icc (P * K) (4 * P * K) := by
  have hp0 : 0 ≤ p := hP.le.trans hp.1
  constructor
  · exact mul_le_mul hp.1 hh.1 hK.le hp0
  · calc
      p * h ≤ (2 * P) * (2 * K) := mul_le_mul hp.2 hh.2 (hK.le.trans hh.1) (by positivity)
      _ = _ := by ring

/-- Exact normalization before estimating the argument of the Poisson weight. -/
theorem normalized_poisson_argument (A K S₁ S₂ h r₁ r₂ : ℝ)
    (hK : 0 < K) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    A * h / (r₁ * r₂) =
      (A * K / (S₁ * S₂)) * (h / K) / ((r₁ / S₁) * (r₂ / S₂)) := by
  field_simp [hK.ne', hS₁.ne', hS₂.ne', hr₁.ne', hr₂.ne']

theorem normalized_argument_window {R z x y : ℝ} (hR : 0 ≤ R)
    (hz : z ∈ Icc (1 : ℝ) 2) (hx : x ∈ Icc (1 : ℝ) 2) (hy : y ∈ Icc (1 : ℝ) 2) :
    R * z / (x * y) ∈ Icc (R / 4) (2 * R) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx.1
  have hy0 : 0 < y := zero_lt_one.trans_le hy.1
  have hxy : 0 < x * y := mul_pos hx0 hy0
  have hlo : 1 ≤ x * y := by
    simpa only [one_mul] using mul_le_mul hx.1 hy.1 zero_le_one hx0.le
  have hhi : x * y ≤ 4 := by
    simpa [show (2 : ℝ) * 2 = 4 by norm_num] using
      mul_le_mul hx.2 hy.2 hy0.le (zero_le_two : (0 : ℝ) ≤ 2)
  constructor
  · apply (le_div_iff₀ hxy).2
    calc
      R / 4 * (x * y) ≤ R / 4 * 4 := mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = R * 1 := by ring
      _ ≤ R * z := mul_le_mul_of_nonneg_left hz.1 hR
  · apply (div_le_iff₀ hxy).2
    calc
      R * z ≤ R * 2 := mul_le_mul_of_nonneg_left hz.2 hR
      _ = (2 * R) * 1 := by ring
      _ ≤ (2 * R) * (x * y) := mul_le_mul_of_nonneg_left hlo (by positivity)

/-- On genuine radical dyads only the three ratios in `[1,2]` enter the window. -/
theorem poisson_argument_of_dyads {A K S₁ S₂ h r₁ r₂ : ℝ}
    (hA : 0 ≤ A) (hK : 0 < K) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂)
    (hh : h ∈ Icc K (2 * K)) (hr₁ : r₁ ∈ Icc S₁ (2 * S₁)) (hr₂ : r₂ ∈ Icc S₂ (2 * S₂)) :
    let R := A * K / (S₁ * S₂)
    A * h / (r₁ * r₂) ∈ Icc (R / 4) (2 * R) := by
  dsimp only
  rw [normalized_poisson_argument A K S₁ S₂ h r₁ r₂ hK hS₁ hS₂
    (hS₁.trans_le hr₁.1) (hS₂.trans_le hr₂.1)]
  exact normalized_argument_window (by positivity) (ratio_mem_Icc hK hh)
    (ratio_mem_Icc hS₁ hr₁) (ratio_mem_Icc hS₂ hr₂)

theorem exists_radical_subdyad {B P p b r : ℝ} (hB : 0 < B) (hP : 0 < P)
    (hp : p ∈ Icc P (2 * P)) (hb : b ∈ Icc B (2 * B)) (hprod : b = p * r) :
    let L := B / (2 * P)
    ∃ S : ℝ, (S = L ∨ S = 2 * L) ∧ r ∈ Icc S (2 * S) := by
  let L := B / (2 * P)
  have hwin := radical_window hB hP hp hb hprod
  by_cases h : r ≤ 2 * L
  · exact ⟨L, Or.inl rfl, hwin.1, h⟩
  · refine ⟨2 * L, Or.inr rfl, le_of_lt (lt_of_not_ge h), ?_⟩
    have htop : 2 * B / P = 2 * (2 * L) := by dsimp [L]; field_simp
    exact hwin.2.trans_eq htop

/-- Refining each coarse radical window to one of its two dyads changes the base scale by at most four. -/
theorem refined_poisson_scale_window {C L₁ L₂ S₁ S₂ : ℝ} (hC : 0 ≤ C)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hS₁ : S₁ ∈ Icc L₁ (2 * L₁)) (hS₂ : S₂ ∈ Icc L₂ (2 * L₂)) :
    C / (S₁ * S₂) ∈ Icc ((C / (L₁ * L₂)) / 4) (C / (L₁ * L₂)) := by
  have hS₁0 := hL₁.trans_le hS₁.1
  have hS₂0 := hL₂.trans_le hS₂.1
  have hL := mul_pos hL₁ hL₂
  have hlo : L₁ * L₂ ≤ S₁ * S₂ := mul_le_mul hS₁.1 hS₂.1 hL₂.le hS₁0.le
  have hhi : S₁ * S₂ ≤ (L₁ * L₂) * 4 := by
    calc
      _ ≤ (2 * L₁) * (2 * L₂) := mul_le_mul hS₁.2 hS₂.2 hS₂0.le (by positivity)
      _ = _ := by ring
  constructor
  · rw [div_div]
    exact div_le_div_of_nonneg_left hC (mul_pos hS₁0 hS₂0) hhi
  · exact div_le_div_of_nonneg_left hC hL hlo

section Ideals

variable {O : Type*} [CommRing O] [IsDedekindDomain O] [Infinite O]

theorem combined_ideal_row_window {P h : Ideal O} {p K : ℝ}
    (hp : 0 < p) (hK : 0 < K) (hP : (Ideal.absNorm P : ℝ) ∈ Icc p (2 * p))
    (hh : (Ideal.absNorm h : ℝ) ∈ Icc K (2 * K)) :
    (Ideal.absNorm (P * h) : ℝ) ∈ Icc (p * K) (4 * p * K) := by
  rw [map_mul, Nat.cast_mul]
  exact combined_row_window hp hK hP hh

theorem inverse_sqrt_ideal_twist_norm_sq_le {P b r : Ideal O} {B p : ℝ}
    (hB : 0 < B) (hp : 0 < p) (hP : (Ideal.absNorm P : ℝ) ∈ Icc p (2 * p))
    (hb : (Ideal.absNorm b : ℝ) ∈ Icc B (2 * B)) (hprod : b = P * r) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖u / ((Real.sqrt (Ideal.absNorm r : ℝ) : ℝ) : ℂ)‖ ^ 2 ≤ 2 * p / B := by
  apply inverse_sqrt_twist_norm_sq_le hB hp hP hb _ hu
  rw [hprod, map_mul, Nat.cast_mul]

/-- The same estimate when the Poisson denominator is the norm of a generator. -/
theorem inverse_modulus_twist_norm_sq_le {P b r : Ideal O} {B p q : ℝ}
    (hB : 0 < B) (hp : 0 < p) (hP : (Ideal.absNorm P : ℝ) ∈ Icc p (2 * p))
    (hb : (Ideal.absNorm b : ℝ) ∈ Icc B (2 * B)) (hprod : b = P * r)
    (hq : 0 ≤ q) (hqnorm : q ^ 2 = (Ideal.absNorm r : ℝ)) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖u / (q : ℂ)‖ ^ 2 ≤ 2 * p / B := by
  have h := inverse_sqrt_ideal_twist_norm_sq_le hB hp hP hb hprod hu
  rwa [← hqnorm, Real.sqrt_sq hq] at h

end Ideals

theorem normalized_block_envelope {X L V C R U α : ℝ}
    (hX : 0 ≤ X) (hL : 0 ≤ L) (hV : 1 ≤ V) (hC : 0 ≤ C) (hR : 0 ≤ R) (hU : 0 ≤ U)
    (hα : 1 ≤ α) (hXV : X ≤ C * R / V) (hLV : L ≤ U / V) :
    V * (X ^ α + X ^ (1 / 6 : ℝ) * L) ≤
        C ^ α * R ^ α + U * C ^ (1 / 6 : ℝ) * R ^ (1 / 6 : ℝ) ∧
      X * L ≤ U * C * R := by
  have hV0 : 0 < V := zero_lt_one.trans_le hV
  have hVα : V ≤ V ^ α := by
    calc
      V = V ^ (1 : ℝ) := (Real.rpow_one V).symm
      _ ≤ V ^ α := Real.rpow_le_rpow_of_exponent_le hV hα
  have hCR := mul_nonneg hC hR
  have hA : V * X ^ α ≤ C ^ α * R ^ α := by
    calc
      _ ≤ V * (C * R / V) ^ α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hX hXV (zero_le_one.trans hα)) hV0.le
      _ = V * ((C ^ α * R ^ α) / V ^ α) := by
        rw [Real.div_rpow hCR hV0.le, Real.mul_rpow hC hR]
      _ ≤ V * ((C ^ α * R ^ α) / V) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hV0 hVα) hV0.le
      _ = _ := by field_simp
  have hXCR : X ≤ C * R := hXV.trans (div_le_self hCR hV)
  have hUL : V * L ≤ U := by
    rw [mul_comm V L]
    exact (le_div_iff₀ hV0).mp hLV
  have hM : V * (X ^ (1 / 6 : ℝ) * L) ≤ U * C ^ (1 / 6 : ℝ) * R ^ (1 / 6 : ℝ) := by
    calc
      _ = X ^ (1 / 6 : ℝ) * (V * L) := by ring
      _ ≤ (C * R) ^ (1 / 6 : ℝ) * U :=
        mul_le_mul (Real.rpow_le_rpow hX hXCR (by norm_num)) hUL (by positivity) (by positivity)
      _ = _ := by rw [Real.mul_rpow hC hR]; ring
  constructor
  · rw [mul_add]
    exact add_le_add hA hM
  · calc
      X * L ≤ (C * R) * U := mul_le_mul hXCR (hLV.trans (div_le_self hU hV)) hL hCR
      _ = _ := by ring

theorem poisson_block_envelope {X L V D B A R α : ℝ}
    (hX : 0 ≤ X) (hL : 0 ≤ L) (hV : 1 ≤ V) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hA : 0 < A) (hR : 0 ≤ R) (hα : 1 ≤ α)
    (hXV : X ≤ D * B ^ 2 / A * R / V) (hLV : L ≤ D * B / V) :
    V * (X ^ α + X ^ (1 / 6 : ℝ) * L) ≤
        (D * B ^ 2 / A) ^ α * R ^ α +
          D * B * (D * B ^ 2 / A) ^ (1 / 6 : ℝ) * R ^ (1 / 6 : ℝ) ∧
      X * L ≤ D ^ 2 * B ^ 3 / A * R := by
  obtain ⟨hmain, hproduct⟩ := normalized_block_envelope hX hL hV
    (show 0 ≤ D * B ^ 2 / A by positivity) hR (mul_nonneg hD hB) hα hXV hLV
  refine ⟨hmain, hproduct.trans_eq ?_⟩
  ring

end GoldbachSexticPoissonDyads

#print axioms GoldbachSexticPoissonDyads.inverse_sqrt_ideal_twist_norm_sq_le
#print axioms GoldbachSexticPoissonDyads.inverse_modulus_twist_norm_sq_le
#print axioms GoldbachSexticPoissonDyads.combined_ideal_row_window
#print axioms GoldbachSexticPoissonDyads.poisson_argument_of_dyads
#print axioms GoldbachSexticPoissonDyads.refined_poisson_scale_window
#print axioms GoldbachSexticPoissonDyads.poisson_block_envelope

/-!
# Finite sextic partitions by norm windows and modulo-four classes

This fragment uses the audited sextic radical decomposition, both crossed
duality phase definitions, and the existing radical-window lemma.
-/

namespace GoldbachSexticPhaseBins
open OAI OAI.ActualEisensteinCubic
open OAI.CanonicalQuadraticSieve hiding O
open OAI.DisjointSexticGauss
open OAI.CompletedGauss (primaryGenerator primaryGenerator_span)
open OAI.ActualEisensteinCoordinates (residue)
open GoldbachSexticCrossedDualPhase (crossedIdealPhase crossedRayPhase)
open scoped BigOperators Classical

noncomputable section
local notation "Id" => Ideal O
local notation "Coord" => OAI.EisensteinEPrimaryPhase.Coord
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

abbrev BinKey := ℕ × Bool × Coord × Coord

def excessScale (k : BinKey) : ℝ := (2 : ℝ) ^ k.1

def radicaldyadBase (B : ℝ) (j : ℕ) : ℝ := B / (2 * (2 : ℝ) ^ j)

def radicalScale (B : ℝ) (k : BinKey) : ℝ :=
  if k.2.1 = true then 2 * radicaldyadBase B k.1 else radicaldyadBase B k.1

def binKey (B : ℝ) (A : Id) : BinKey :=
  let j := (Ideal.absNorm (radicalExcess A)).log2
  (j, (if N[A.radical] ≤ 2 * radicaldyadBase B j then false else true),
    residue (primaryRadical A), residue (primaryGenerator (radicalExcess A)))

def binKeys (B : ℝ) (cols : Finset Id) : Finset BinKey := cols.image (binKey B)

def binCols (B : ℝ) (cols : Finset Id) (k : BinKey) : Finset Id :=
  cols.filter (fun A => binKey B A = k)

theorem sum_binCols {M : Type*} [AddCommMonoid M] (B : ℝ) (cols : Finset Id) (f : Id → M) :
    (∑ A ∈ cols, f A) = ∑ k ∈ binKeys B cols, ∑ A ∈ binCols B cols k, f A :=
  (Finset.sum_fiberwise_of_maps_to (fun _A hA => Finset.mem_image_of_mem (binKey B) hA) f).symm

theorem sum_two_binCols {M : Type*} [AddCommMonoid M] (B₁ B₂ : ℝ)
    (left right : Finset Id) (F : Id → Id → M) :
    (∑ A ∈ left, ∑ B ∈ right, F A B) =
      ∑ k ∈ binKeys B₁ left, ∑ l ∈ binKeys B₂ right,
        ∑ A ∈ binCols B₁ left k, ∑ B ∈ binCols B₂ right l, F A B := by
  rw [sum_binCols B₁ left (fun A => ∑ B ∈ right, F A B)]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = ∑ A ∈ binCols B₁ left k, ∑ l ∈ binKeys B₂ right,
          ∑ B ∈ binCols B₂ right l, F A B :=
      Finset.sum_congr rfl (fun A _ => sum_binCols B₂ right (F A))
    _ = _ := Finset.sum_comm

theorem coeffMass_eq_sum_bins (B : ℝ) (cols : Finset Id) (coeff : Id → ℂ) :
    (∑ A ∈ cols, ‖coeff A‖ ^ 2) =
      ∑ k ∈ binKeys B cols, ∑ A ∈ binCols B cols k, ‖coeff A‖ ^ 2 :=
  sum_binCols B cols (fun A => ‖coeff A‖ ^ 2)

theorem primaryGenerator_radical (A : Id) (hA : Supported A) :
    primaryGenerator A.radical = primaryRadical A := by
  rw [← primaryRadical_span A hA]
  exact primaryGenerator_span _ (primaryRadical_ne_zero A hA) (primaryRadical_primary A hA)

theorem radical_mul_excess (A : Id) (hA : Supported A) :
    A.radical * radicalExcess A = A := by
  rw [← primaryRadical_span A hA, primaryRadical_mul_excess A hA]

private theorem excess_norm_nonzero (A : Id) (hA : Supported A) :
    Ideal.absNorm (radicalExcess A) ≠ 0 :=
  fun h => (radicalExcess_supported A hA).1 (Ideal.absNorm_eq_zero_iff.mp h)

theorem excess_window (B : ℝ) (A : Id) (hA : Supported A) :
    N[radicalExcess A] ∈ Set.Icc (excessScale (binKey B A)) (2 * excessScale (binKey B A)) := by
  have hn := excess_norm_nonzero A hA
  have hl := Nat.log2_self_le hn
  have hh := (Nat.lt_log2_self (n := Ideal.absNorm (radicalExcess A))).le
  change N[radicalExcess A] ∈ Set.Icc ((2 : ℝ) ^ (Ideal.absNorm (radicalExcess A)).log2)
    (2 * (2 : ℝ) ^ (Ideal.absNorm (radicalExcess A)).log2)
  constructor
  · exact_mod_cast hl
  · rw [pow_succ, mul_comm] at hh
    exact_mod_cast hh

theorem binCols_windows {B : ℝ} (hB : 0 < B) {cols : Finset Id}
    (hcols : ∀ A ∈ cols, Supported A)
    (hdyad : ∀ A ∈ cols, N[A] ∈ Set.Icc B (2 * B))
    {k : BinKey} {A : Id} (ha : A ∈ binCols B cols k) :
    N[radicalExcess A] ∈ Set.Icc (excessScale k) (2 * excessScale k) ∧
      N[A.radical] ∈ Set.Icc (radicalScale B k) (2 * radicalScale B k) := by
  obtain ⟨hcol, hkey⟩ := Finset.mem_filter.mp ha
  subst k
  have hp := excess_window B A (hcols A hcol)
  refine ⟨hp, ?_⟩
  let P := excessScale (binKey B A)
  let L := B / (2 * P)
  have hP : 0 < P := by dsimp [P, excessScale]; positivity
  have hpN : N[A] = N[radicalExcess A] * N[A.radical] := by
    have h := congrArg (fun I : Id => N[I]) (radical_mul_excess A (hcols A hcol)).symm
    simpa only [map_mul, Nat.cast_mul, mul_comm] using h
  have hw := GoldbachSexticPoissonDyads.radical_window hB hP hp (hdyad A hcol) hpN
  have hL : radicaldyadBase B (binKey B A).1 = L := rfl
  have htop : 2 * B / P = 2 * (2 * L) := by
    dsimp only [L]
    field_simp
  have hwindow : N[A.radical] ∈ Set.Icc L (2 * (2 * L)) := ⟨hw.1, hw.2.trans_eq htop⟩
  by_cases hr : N[A.radical] ≤ 2 * L
  · have hr' : N[A.radical] ≤ 2 * radicaldyadBase B (Ideal.absNorm (radicalExcess A)).log2 := hr
    have hscale : radicalScale B (binKey B A) = L := by
      simp only [radicalScale, binKey, hr', ite_true, Bool.false_eq_true, ite_false]
      exact hL
    rw [hscale]
    exact ⟨hwindow.1, hr⟩
  · have hr' : ¬ N[A.radical] ≤ 2 * radicaldyadBase B (Ideal.absNorm (radicalExcess A)).log2 := hr
    have hscale : radicalScale B (binKey B A) = 2 * L := by
      simp only [radicalScale, binKey, hr', ite_false, ite_true]
      rw [← hL]
      rfl
    rw [hscale]
    exact ⟨(lt_of_not_ge hr).le, hwindow.2⟩

def crtClassPhase (k l : BinKey) : ℂ :=
  MixedCrossSeparation.quadraticRayPair k.2.2.1 l.2.2.1

def crossedClassPhase (k l : BinKey) : ℂ :=
  crossedRayPhase k.2.2.1 k.2.2.2 l.2.2.1 l.2.2.2

theorem bin_pair_phases {B₁ B₂ : ℝ} {left right : Finset Id} {k l : BinKey} {A B : Id}
    (hA : Supported A) (hB : Supported B) (ha : A ∈ binCols B₁ left k) (hb : B ∈ binCols B₂ right l) :
    MixedCrossSeparation.quadraticRayPair (residue (primaryRadical A)) (residue (primaryRadical B)) =
        crtClassPhase k l ∧
      crossedIdealPhase A.radical (radicalExcess A) B.radical (radicalExcess B) =
        crossedClassPhase k l := by
  rw [← (Finset.mem_filter.mp ha).2, ← (Finset.mem_filter.mp hb).2]
  exact ⟨rfl, by rw [crossedIdealPhase, primaryGenerator_radical A hA, primaryGenerator_radical B hB]; rfl⟩

theorem sum_crossed_phases_by_bins (B₁ B₂ : ℝ) (left right : Finset Id)
    (hleft : ∀ A ∈ left, Supported A) (hright : ∀ B ∈ right, Supported B)
    (F : Id → Id → ℂ) :
    (∑ A ∈ left, ∑ B ∈ right,
      (MixedCrossSeparation.quadraticRayPair (residue (primaryRadical A)) (residue (primaryRadical B)) *
        crossedIdealPhase A.radical (radicalExcess A) B.radical (radicalExcess B)) * F A B) =
      ∑ k ∈ binKeys B₁ left, ∑ l ∈ binKeys B₂ right,
        (crtClassPhase k l * crossedClassPhase k l) *
          ∑ A ∈ binCols B₁ left k, ∑ B ∈ binCols B₂ right l, F A B := by
  rw [sum_two_binCols B₁ B₂ left right]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A ha
  apply Finset.sum_congr rfl
  intro B hb
  have hp := bin_pair_phases (hleft A (Finset.mem_filter.mp ha).1)
    (hright B (Finset.mem_filter.mp hb).1) ha hb
  rw [hp.1, hp.2]

theorem excessScale_pos (k : BinKey) : 0 < excessScale k := by
  unfold excessScale
  positivity

theorem radicalScale_choices (B : ℝ) (k : BinKey) :
    radicalScale B k = B / (2 * excessScale k) ∨
      radicalScale B k = 2 * (B / (2 * excessScale k)) := by
  by_cases hk : k.2.1 = true <;> simp [radicalScale, hk, excessScale, radicaldyadBase]

theorem radicalScale_pos {B : ℝ} (hB : 0 < B) (k : BinKey) : 0 < radicalScale B k := by
  have hp := excessScale_pos k
  rcases radicalScale_choices B k with h | h <;> rw [h] <;> positivity

/-- An excess divides its original ideal, so its norm never exceeds the
original dyadic cap. -/
private theorem excess_norm_le (A : Id) (hA : Supported A) : N[radicalExcess A] ≤ N[A] := by
  have hd : radicalExcess A ∣ A := ⟨A.radical, by rw [mul_comm, radical_mul_excess A hA]⟩
  have hN : Ideal.absNorm A ≠ 0 := fun e => hA.1 (Ideal.absNorm_eq_zero_iff.mp e)
  exact_mod_cast Nat.le_of_dvd (Nat.pos_iff_ne_zero.mpr hN) (map_dvd Ideal.absNorm hd)

/-- There are two choices of radical interval and sixteen choices for
each modulo-four coordinate. The excess dyad gives the only logarithm. -/
theorem binKeys_card_le_log (B : ℝ) (hB : 1 ≤ B) (cols : Finset Id)
    (hcols : ∀ A ∈ cols, Supported A)
    (hdyad : ∀ A ∈ cols, N[A] ∈ Set.Icc B (2 * B)) :
    (binKeys B cols).card ≤ 512 * (Nat.log2 ⌊2 * B⌋₊ + 1) := by
  have hB2 : 0 ≤ 2 * B := by linarith
  let n := ⌊2 * B⌋₊
  have hn : 1 ≤ n := (Nat.le_floor_iff hB2).mpr (by norm_num; linarith)
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_one.trans_le hn)
  let all : Finset BinKey :=
    Finset.range (n.log2 + 1) ×ˢ (Finset.univ : Finset (Bool × Coord × Coord))
  have hsub : binKeys B cols ⊆ all := by
    intro k hk
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hk
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), Finset.mem_univ _⟩
    apply (Nat.le_log2 hn0).mpr
    have hp := Nat.log2_self_le (excess_norm_nonzero A (hcols A hA))
    exact hp.trans ((Nat.le_floor_iff hB2).mpr ((excess_norm_le A (hcols A hA)).trans (hdyad A hA).2))
  calc
    _ ≤ all.card := Finset.card_le_card hsub
    _ = _ := by
      simp only [all, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_prod,
        Fintype.card_bool, ZMod.card]
      norm_num
      exact Nat.mul_comm _ _

/-- For every positive epsilon the number of occupied bins is at most
a constant times the original cap to the epsilon. -/
theorem binKeys_card_small_power (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ), 1 ≤ B → ∀ cols : Finset Id,
      (∀ A ∈ cols, Supported A) → (∀ A ∈ cols, N[A] ∈ Set.Icc B (2 * B)) →
      ((binKeys B cols).card : ℝ) ≤ C * B ^ ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := 512 * (((2 : ℝ) ^ ε) / (ε * Real.log 2) + 1)
  refine ⟨C, by dsimp [C]; positivity, fun B hB cols hcols hdyad => ?_⟩
  let n := ⌊2 * B⌋₊
  have hB2 : 0 ≤ 2 * B := by linarith
  have hn : 1 ≤ n := (Nat.le_floor_iff hB2).mpr (by norm_num; linarith)
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_one.trans_le hn
  have hlog : (n.log2 : ℝ) ≤ Real.logb 2 (2 * B) :=
    (Real.log2_le_logb n).trans (Real.logb_le_logb_of_le (by norm_num)
      hnpos (Nat.floor_le hB2))
  have hlogp : Real.logb 2 (2 * B) ≤ (((2 : ℝ) ^ ε) / (ε * Real.log 2)) * B ^ ε := by
    calc
      _ ≤ ((2 * B) ^ ε / ε) / Real.log 2 :=
        div_le_div_of_nonneg_right (Real.log_le_rpow_div hB2 hε) hlog2.le
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) (zero_le_one.trans hB), div_div]
        ring
  calc
    _ ≤ 512 * ((n.log2 : ℝ) + 1) := by
      exact_mod_cast binKeys_card_le_log B hB cols hcols hdyad
    _ ≤ 512 * ((((2 : ℝ) ^ ε) / (ε * Real.log 2)) * B ^ ε + B ^ ε) :=
      mul_le_mul_of_nonneg_left (add_le_add (hlog.trans hlogp) (Real.one_le_rpow hB hε.le)) (by norm_num)
    _ = _ := by dsimp only [C]; ring

/-- The two occupied-side class phases have norm one. -/
theorem bin_pair_phase_norms {B₁ B₂ : ℝ} {left right : Finset Id} {k l : BinKey} {A B : Id}
    (hA : Supported A) (hB : Supported B) (ha : A ∈ binCols B₁ left k) (hb : B ∈ binCols B₂ right l) :
    ‖crtClassPhase k l‖ = 1 ∧ ‖crossedClassPhase k l‖ = 1 := by
  obtain ⟨hc, hcross⟩ := bin_pair_phases hA hB ha hb
  have hAr := primaryRadical_supported A hA
  have hBr := primaryRadical_supported B hB
  have hoa := CanonicalRowCompletion.supported_residue_odd _ hAr
  have hob := CanonicalRowCompletion.supported_residue_odd _ hBr
  constructor
  · rw [← hc, QuadraticAllOddCRT.quadraticRayPair_eq_sign _ _ hoa hob,
      QuadraticAllOddCRT.quadraticRaySign, ite_eq_left ⟨hoa, hob⟩]
    split_ifs <;> norm_num
  · rw [← hcross]
    have hsA : Supported A.radical := (primaryRadical_span A hA) ▸ hAr
    have hsB : Supported B.radical := (primaryRadical_span B hB) ▸ hBr
    exact GoldbachSexticCrossedDualPhase.norm_crossed_ideal_phase A.radical (radicalExcess A)
      B.radical (radicalExcess B) hsA (radicalExcess_supported A hA) hsB (radicalExcess_supported B hB)

theorem binPair_card_small_power (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B₁ B₂ : ℝ), 1 ≤ B₁ → 1 ≤ B₂ →
      ∀ left right : Finset Id,
      (∀ A ∈ left, Supported A) → (∀ A ∈ left, N[A] ∈ Set.Icc B₁ (2 * B₁)) →
      (∀ A ∈ right, Supported A) → (∀ A ∈ right, N[A] ∈ Set.Icc B₂ (2 * B₂)) →
      (((binKeys B₁ left) ×ˢ (binKeys B₂ right)).card : ℝ) ≤ C * (B₁ * B₂) ^ ε := by
  obtain ⟨C, hC, hbound⟩ := binKeys_card_small_power ε hε
  refine ⟨C ^ 2, by positivity, fun B₁ B₂ hB₁ hB₂ left right hl hld hr hrd => ?_⟩
  rw [Finset.card_product, Nat.cast_mul, Real.mul_rpow (zero_le_one.trans hB₁) (zero_le_one.trans hB₂)]
  calc
    _ ≤ (C * B₁ ^ ε) * (C * B₂ ^ ε) := mul_le_mul (hbound B₁ hB₁ left hl hld)
      (hbound B₂ hB₂ right hr hrd) (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

end
end GoldbachSexticPhaseBins

#print axioms GoldbachSexticPhaseBins.binCols_windows
#print axioms GoldbachSexticPhaseBins.coeffMass_eq_sum_bins
#print axioms GoldbachSexticPhaseBins.sum_crossed_phases_by_bins
#print axioms GoldbachSexticPhaseBins.binKeys_card_le_log
#print axioms GoldbachSexticPhaseBins.binKeys_card_small_power
#print axioms GoldbachSexticPhaseBins.bin_pair_phase_norms
#print axioms GoldbachSexticPhaseBins.binPair_card_small_power


open scoped BigOperators Classical

namespace GoldbachSexticLatticeBands

open OAI.ConcretePrimeRowBridge (rowNormDisk mem_rowNormDisk)

abbrev Eis := OAI.ActualEisensteinCubic.O

noncomputable def rowNorm (z : Eis) : ℕ := Ideal.absNorm (Ideal.span {z})

theorem rowNorm_ne_zero {z : Eis} (hz : z ≠ 0) : rowNorm z ≠ 0 :=
  Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hz)

theorem row_ne_zero_of_norm_pos {z : Eis} (hz : 0 < rowNorm z) : z ≠ 0 := by
  intro h
  exact hz.ne' (Ideal.absNorm_eq_zero_iff.mpr (Ideal.span_singleton_eq_bot.mpr h))

noncomputable def dyadicRows (j : ℕ) : Finset Eis :=
  (rowNormDisk (2 ^ (j + 1))).filter fun z => 2 ^ j ≤ rowNorm z ∧ rowNorm z < 2 ^ (j + 1)

theorem mem_dyadicRows {j : ℕ} {z : Eis} :
    z ∈ dyadicRows j ↔ 2 ^ j ≤ rowNorm z ∧ rowNorm z < 2 ^ (j + 1) := by
  rw [dyadicRows, Finset.mem_filter, mem_rowNormDisk]
  refine ⟨fun h => h.2, fun h => ⟨⟨?_, h.2.le⟩, h⟩⟩
  exact (pow_pos (by decide : (0 : ℕ) < 2) j).trans_le h.1

theorem dyadicRows_window {j : ℕ} {z : Eis} (hz : z ∈ dyadicRows j) :
    (2 : ℝ) ^ j ≤ rowNorm z ∧ (rowNorm z : ℝ) ≤ 2 * (2 : ℝ) ^ j := by
  obtain ⟨hl, hu⟩ := mem_dyadicRows.mp hz
  refine ⟨by exact_mod_cast hl, ?_⟩
  rw [mul_comm, ← pow_succ]
  exact_mod_cast hu.le

noncomputable def dyadicEquiv : {z : Eis // z ≠ 0} ≃ Σ j : ℕ, dyadicRows j where
  toFun z := ⟨Nat.log 2 (rowNorm z), ⟨z, mem_dyadicRows.mpr
    ⟨Nat.pow_log_le_self 2 (rowNorm_ne_zero z.property), Nat.lt_pow_succ_log_self (by decide) _⟩⟩⟩
  invFun s := ⟨s.2, row_ne_zero_of_norm_pos ((pow_pos (by decide : (0 : ℕ) < 2) _).trans_le
    (mem_dyadicRows.mp s.2.property).1)⟩
  left_inv _ := Subtype.ext rfl
  right_inv s := by
    obtain ⟨j, z, hz⟩ := s
    obtain ⟨hl, hu⟩ := mem_dyadicRows.mp hz
    have hj := Nat.log_eq_of_pow_le_of_lt_pow hl hu
    apply Sigma.ext hj
    subst j
    rfl

theorem tsum_eq_tsum_dyadicRows (f : Eis → ℂ) (h₀ : f 0 = 0) (hf : Summable f) :
    (∑' z, f z) = ∑' j, ∑ z ∈ dyadicRows j, f z := by
  let g : (Σ j : ℕ, dyadicRows j) → ℂ := fun s => f s.2.val
  have hsub : Summable (fun z : {z : Eis // z ≠ 0} => f z.val) := hf.subtype (fun z => z ≠ 0)
  have hg : Summable g :=
    (dyadicEquiv.symm.summable_iff (f := fun z : {z : Eis // z ≠ 0} => f z.val)).mpr hsub
  have hzero : (∑' z : {z : Eis | z ≠ 0}, f z.val) = ∑' z, f z := by
    apply tsum_subtype_eq_of_support_subset (f := f) (s := {z : Eis | z ≠ 0})
    intro z hz
    change z ≠ 0
    intro hz0
    exact hz (hz0.symm ▸ h₀)
  calc
    _ = ∑' z : {z : Eis | z ≠ 0}, f z.val := hzero.symm
    _ = ∑' s, g s := dyadicEquiv.tsum_eq g
    _ = ∑' j, ∑' z : dyadicRows j, f z.val := hg.tsum_sigma' (fun _ => Summable.of_finite)
    _ = _ := by simp only [tsum_fintype, Finset.sum_coe_sort]

end GoldbachSexticLatticeBands

#print axioms GoldbachSexticLatticeBands.tsum_eq_tsum_dyadicRows


open scoped BigOperators Classical
open OAI.CompletedGauss (primaryGenerator)
open OAI.CanonicalRowCompletion (idealRowHom)
open OAI.IdealMobiusDivisorSum (idealDivisors)
open GoldbachSexticCrossedEnergy GoldbachSexticCrossedFourierBlock

namespace GoldbachSexticActualCrossedSide

abbrev Eis := OAI.ActualEisensteinCubic.O

noncomputable def idealSide {ι γ : Type*} (Rows : Finset Eis) (Cols Labels : Finset (Ideal Eis))
    (group : ι → γ) (opposite : ι → Ideal Eis) (dual : ι → Eis)
    (sharp common : γ → Ideal Eis)
    (hrow : ∀ i, primaryGenerator (opposite i) * dual i ∈ Rows)
    (hlabel : ∀ x : γ × Cols, sharp x.1 * common x.1 * x.2.val ∈ Labels)
    (twist : γ × Cols → ℂ) (ratio : γ × Cols → ℝ) (conj : Bool) : Side ι Labels γ Rows Cols where
  row i := (group i, ⟨primaryGenerator (opposite i) * dual i, hrow i⟩)
  column x := ⟨sharp x.1 * common x.1 * x.2.val, hlabel x⟩
  matrix z j := if conj then star (idealRowHom z.val j.val) else idealRowHom z.val j.val
  twist := twist
  ratio := ratio

private theorem matrix_star_operator_bound {ρ σ : Type*} [Fintype ρ] [Fintype σ]
    (M : ρ → σ → ℂ) (K : ℝ)
    (hM : ∀ v : σ → ℂ, (∑ r, ‖∑ j, M r j * v j‖ ^ 2) ≤ K * ∑ j, ‖v j‖ ^ 2) :
    ∀ v : σ → ℂ, (∑ r, ‖∑ j, star (M r j) * v j‖ ^ 2) ≤ K * ∑ j, ‖v j‖ ^ 2 := by
  intro v
  have hEq (r : ρ) : (∑ j, star (M r j) * v j) = star (∑ j, M r j * star (v j)) := by
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [star_mul, star_star, mul_comm]
  simpa only [hEq, norm_star] using hM (fun j => star (v j))

theorem ideal_side_bounds {ι γ : Type*} [Fintype ι] [Fintype γ]
    (Rows : Finset Eis) (Cols Labels : Finset (Ideal Eis))
    (group : ι → γ) (opposite : ι → Ideal Eis) (dual : ι → Eis)
    (sharp common : γ → Ideal Eis)
    (hrow : ∀ i, primaryGenerator (opposite i) * dual i ∈ Rows)
    (hlabel : ∀ x : γ × Cols, sharp x.1 * common x.1 * x.2.val ∈ Labels)
    (twist : γ × Cols → ℂ) (ratio : γ × Cols → ℝ) (conj : Bool)
    (hRowKey : Function.Injective (fun i => (group i, opposite i, dual i)))
    (hLabelKey : Function.Injective (fun x : γ × Cols => (sharp x.1, common x.1, x.2.val)))
    (hGen : ∀ i, primaryGenerator (opposite i) ≠ 0)
    (hSharp : ∀ g, sharp g ≠ 0) (hCommon : ∀ g, common g ≠ 0)
    (hRows : ∀ z : Rows, z.val ≠ 0) (hLabels : ∀ j : Labels, j.val ≠ 0)
    (D E K T : ℝ) (hD : 0 ≤ D) (hE : 0 ≤ E) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hRD : ∀ z : Rows, ((idealDivisors (Ideal.span {z.val})).card : ℝ) ≤ D)
    (hCD : ∀ j : Labels, ((idealDivisors j.val).card : ℝ) ^ 2 ≤ E)
    (hOperator : ∀ v : Cols → ℂ,
      (∑ z : Rows, ‖∑ j : Cols, idealRowHom z.val j.val * v j‖ ^ 2) ≤ K * ∑ j, ‖v j‖ ^ 2)
    (hTwist : ∀ x, ‖twist x‖ ^ 2 ≤ T) (hRatio : ∀ x, 1 ≤ ratio x ∧ ratio x ≤ 2) :
    let s := idealSide Rows Cols Labels group opposite dual sharp common hrow hlabel twist ratio conj
    ∃ b : SideBounds s, b.energyFactor = D * K * T * E := by
  let s := idealSide Rows Cols Labels group opposite dual sharp common hrow hlabel twist ratio conj
  have hr (x : γ × Rows) : (fiberCard s.row x : ℝ) ≤ D := by
    obtain ⟨g, z⟩ := x
    have hEq : fiberSet s.row (g, z) = fiberSet
        (fun i => (group i, primaryGenerator (opposite i) * dual i)) (g, z.val) := by
      ext i
      simp only [mem_fiberSet, s, idealSide, Prod.mk.injEq, Subtype.ext_iff]
    have hCount := row_fiber_le_divisors group opposite dual hRowKey hGen g z.val (hRows z)
    unfold fiberCard at hCount ⊢
    rw [hEq]
    exact (by exact_mod_cast hCount :
      ((fiberSet (fun i => (group i, primaryGenerator (opposite i) * dual i)) (g, z.val)).card : ℝ) ≤
        (idealDivisors (Ideal.span {z.val})).card).trans (hRD z)
  have hc (j : Labels) : (fiberCard s.column j : ℝ) ≤ E := by
    have hEq : fiberSet s.column j = fiberSet
        (fun x : γ × Cols => sharp x.1 * common x.1 * x.2.val) j.val := by
      ext x
      simp only [mem_fiberSet, s, idealSide, Subtype.ext_iff]
    have hCount := column_fiber_le_divisors_sq (fun x : γ × Cols => sharp x.1)
      (fun x => common x.1) (fun x => x.2.val) (fun x => hSharp x.1) (fun x => hCommon x.1)
      hLabelKey j.val (hLabels j)
    unfold fiberCard at hCount ⊢
    rw [hEq]
    exact (by exact_mod_cast hCount :
      ((fiberSet (fun x : γ × Cols => sharp x.1 * common x.1 * x.2.val) j.val).card : ℝ) ≤
        ((idealDivisors j.val).card : ℝ) ^ 2).trans (hCD j)
  have hM : ∀ v : Cols → ℂ, (∑ z : Rows, ‖∑ j : Cols, s.matrix z j * v j‖ ^ 2) ≤
      K * ∑ j, ‖v j‖ ^ 2 := by
    cases conj
    · simpa only [s, idealSide, Bool.false_eq_true, ite_false] using hOperator
    · simpa only [s, idealSide, ite_true] using
        matrix_star_operator_bound (fun (z : Rows) (j : Cols) => idealRowHom z.val j.val) K hOperator
  exact ⟨⟨D, E, K, T, hD, hE, hK, hT, hr, hc, hM, hTwist, hRatio⟩, rfl⟩

end GoldbachSexticActualCrossedSide

#print axioms GoldbachSexticActualCrossedSide.ideal_side_bounds

/-!
Replay after the checked disjoint sextic Poisson and finite divisor assembly
fragments, with `GbSexticLatticeBands` and `GbSexticCrossedDualPhase` available.
-/

namespace OAI.DisjointSexticGauss

open scoped BigOperators Classical SchwartzMap
open ActualEisensteinCubic CanonicalRowCompletion CanonicalQuadraticSieve
open EisensteinEmbedding ConcreteTraceCRT EisensteinSchwartzPoisson
open FiniteGaussPhase GaussGeneratorTransport UniqueFactorizationMonoid
open GoldbachSexticLatticeBands (dyadicEquiv dyadicRows rowNorm tsum_eq_tsum_dyadicRows)
open GoldbachSexticDivisorAssembly (coprimeOffDiagonal disk radialWeight)

noncomputable section
local notation "O" => ActualEisensteinCubic.O
local notation "J[" a "]" => (Ideal.span ({a} : Set O))

theorem sixthPowerFree_of_factor_counts (A : Ideal O) (hA : A ≠ 0)
    (hcount : ∀ P : Ideal O, (normalizedFactors A).count P < 6) : SixthPowerFree A := by
  intro D hD
  by_contra hunit
  have hD0 : D ≠ 0 := by
    intro hz
    obtain ⟨Q, hQ⟩ := hD
    exact hA (by simpa [hz] using hQ)
  have hf : normalizedFactors D ≠ 0 := by
    intro hz
    have he := Ideal.prod_normalizedFactors_eq_self hD0
    rw [hz, Multiset.prod_zero] at he
    exact hunit (he ▸ isUnit_one)
  obtain ⟨P, hP⟩ := Multiset.exists_mem_of_ne_zero hf
  have hp := prime_of_normalized_factor P hP
  have hdiv : P ^ 6 ∣ A := (pow_dvd_pow_of_dvd (dvd_of_mem_normalizedFactors hP) 6).trans hD
  have hle := (dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero 6 hp.ne_zero) hA).mp hdiv
  rw [hp.irreducible.normalizedFactors_pow, normalize_eq] at hle
  have hP6 := (Multiset.le_iff_count.mp hle) P
  rw [Multiset.count_replicate_self] at hP6
  exact (not_le_of_gt (hcount P)) hP6

theorem primaryRadical_eq_primaryGenerator (A : Ideal O) (hA : Supported A) :
    primaryRadical A = CompletedGauss.primaryGenerator A.radical := by
  rw [← primaryRadical_span A hA, CompletedGauss.primaryGenerator_span _
    (primaryRadical_ne_zero A hA) (primaryRadical_primary A hA)]

theorem idealRowHom_zero_of_ne_one (A : Ideal O) (hA : Supported A) (hne : A ≠ 1) :
    idealRowHom (0 : O) A = 0 := by
  have hf : normalizedFactors A ≠ 0 := by
    intro hz
    have he := Ideal.prod_normalizedFactors_eq_self hA.1
    rw [hz, Multiset.prod_zero] at he
    exact hne he.symm
  obtain ⟨P, hP⟩ := Multiset.exists_mem_of_ne_zero hf
  exact idealRowHom_zero_of_dvd 0 (prime_of_normalized_factor P hP)
    (dvd_of_mem_normalizedFactors hP) (Ideal.zero_mem P)

theorem opposite_row_zero (A B : Ideal O) (hA : Supported A) (hB : Supported B)
    (hne : A ≠ B) : idealRowHom (0 : O) A * star (idealRowHom (0 : O) B) = 0 := by
  by_cases hA1 : A = 1
  · have hB1 : B ≠ 1 := fun e => hne (hA1.trans e.symm)
    rw [idealRowHom_zero_of_ne_one B hB hB1, star_zero, mul_zero]
  · rw [idealRowHom_zero_of_ne_one A hA hA1, zero_mul]

theorem norm_idealRadicalGauss (A : Ideal O) (hA : Supported A) (hf : SixthPowerFree A) :
    ‖idealRadicalGauss A hA‖ = 1 := by
  let p (P : CompletedGauss.PrimeIndex A) := CompletedGauss.primaryPrime P.val
  let a := primaryRadical A
  let j := primeExponent A
  have hp (P : CompletedGauss.PrimeIndex A) : J[p P] = P.val := primaryPrime_span A hA P
  let (P : CompletedGauss.PrimeIndex A) : J[p P].IsMaximal :=
    (hp P).symm ▸ inferInstanceAs (P.val.IsMaximal)
  have hcop : Pairwise (Function.onFun IsCoprime (fun P => J[p P])) := by
    intro P Q hne
    change IsCoprime J[p P] J[p Q]
    rw [hp P, hp Q]
    exact primeIndex_coprime A hne
  have hg (P : CompletedGauss.PrimeIndex A) : lambda ∉ J[p P] := by
    rw [hp P]
    exact (hA.2 P.val (primeIndex_mem A P)).1
  have hc (P : CompletedGauss.PrimeIndex A) : ringChar (O ⧸ J[p P]) ≠ 2 := by
    rw [hp P]
    exact (hA.2 P.val (primeIndex_mem A P)).2
  have ha : J[a] = ∏ P, J[p P] := span_finset_prod Finset.univ p
  have hpow : (∏ P, J[p P] ^ j P) = A := by
    simp only [hp, primePow_product_eq A hA, j]
  have hj := primeExponent_ne_zero A
  have hrow (x : O ⧸ J[a]) : principalSexticRow (fun P => J[p P]) hcop hg j a ha x =
      radicalCharacter a A hA (primaryRadical_span A hA).symm x := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [principalSexticRow_mk, radicalCharacter_mk, finiteSexticRow_eq_idealRowHom_pow _ hg j hj, hpow]
  have hgauss : idealRadicalGauss A hA = canonicalProductGauss p (primaryPrime_nonzero A hA) hcop hg j := by
    rw [← principalNormalizedGauss_eq_product p (primaryPrime_nonzero A hA) hcop hg j]
    unfold idealRadicalGauss normalizedRowGauss principalNormalizedGauss positiveTrace gaussSum
    apply congrArg (fun s : ℂ => s / (‖eisEmbedding a‖ : ℂ))
    exact Finset.sum_congr rfl (fun x _ => congrArg (fun y : ℂ => y * _) (hrow x).symm)
  rw [hgauss]
  exact norm_canonicalProductGauss p (primaryPrime_nonzero A hA) hcop hg hc j hj
    (primeExponent_lt_six A hA hf)

def supportedRadicalGauss (A : Ideal O) : ℂ :=
  if hA : Supported A then idealRadicalGauss A hA else 0

theorem local_root_number_product_norm_le_one (A B : Ideal O) (hA : Supported A) (hB : Supported B)
    (hAf : SixthPowerFree A) (hBf : SixthPowerFree B) :
    ‖supportedRadicalGauss A * star (supportedRadicalGauss B)‖ ≤ 1 := by
  rw [supportedRadicalGauss, supportedRadicalGauss, dite_eq_left hA, dite_eq_left hB, norm_mul, norm_star,
    norm_idealRadicalGauss A hA hAf, norm_idealRadicalGauss B hB hBf, one_mul]

def radicalNorm (A : Ideal O) : ℝ := Ideal.absNorm A.radical

def oppositeExcessPhase (A B : Ideal O) : ℂ :=
  idealRowHom (primaryRadical B) (radicalExcess A) *
    star (idealRowHom (primaryRadical A) (radicalExcess B))

def fixedPairRoot (A B : Ideal O) : ℂ :=
  MixedCrossSeparation.quadraticRayPair
    (ActualEisensteinCoordinates.residue (primaryRadical A))
    (ActualEisensteinCoordinates.residue (primaryRadical B)) * idealRowHom (-1) B *
      (supportedRadicalGauss A * star (supportedRadicalGauss B))

def dualRadialArgument (X : ℝ) (A B : Ideal O) (h : O) : ℝ :=
  X * (rowNorm h : ℝ) / (radicalNorm A * radicalNorm B)

def dualBand (W : 𝓢(ℝ, ℂ)) (X : ℝ) (A B : Ideal O) (j : ℕ) : ℂ :=
  ∑ h ∈ dyadicRows j,
    star (idealRowHom h A) * idealRowHom h B * paperRadialFourier W (dualRadialArgument X A B h)

theorem radicalNorm_eq_generator_sq (A : Ideal O) (hA : Supported A) :
    radicalNorm A = ‖eisEmbedding (primaryRadical A)‖ ^ 2 := by
  rw [radicalNorm, ← primaryRadical_span A hA, eisEmbedding_norm_sq_eq_absNorm_span]

theorem radicalNorm_pos (A : Ideal O) (hA : Supported A) : 0 < radicalNorm A := by
  rw [radicalNorm_eq_generator_sq A hA]
  exact sq_pos_of_pos (norm_pos_iff.mpr (eisEmbedding_ne_zero (primaryRadical_ne_zero A hA)))

theorem dualRadialArgument_eq_embedding (X : ℝ) (A B : Ideal O)
    (hA : Supported A) (hB : Supported B) (h : O) :
    dualRadialArgument X A B h = X * ‖eisEmbedding h‖ ^ 2 /
      ‖eisEmbedding (primaryRadical A * primaryRadical B)‖ ^ 2 := by
  rw [dualRadialArgument, rowNorm, eisEmbedding_norm_sq_eq_absNorm_span,
    radicalNorm_eq_generator_sq A hA, radicalNorm_eq_generator_sq B hB, map_mul, norm_mul, mul_pow]

theorem summable_dualRadialFourier_norm (A B : Ideal O) (hA : Supported A) (hB : Supported B)
    (W : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X) :
    Summable (fun h : O => ‖paperRadialFourier W (dualRadialArgument X A B h)‖) := by
  have ht : 0 < X / (radicalNorm A * radicalNorm B) :=
    div_pos hX (mul_pos (radicalNorm_pos A hA) (radicalNorm_pos B hB))
  convert paperRadialFourier_lattice_summable_norm W _ ht using 1
  funext h
  rw [dualRadialArgument, rowNorm, ← eisEmbedding_norm_sq_eq_absNorm_span]
  ring_nf

theorem fixedPairRoot_norm_le_one (A B : Ideal O) (hA : Supported A) (hB : Supported B)
    (hAf : SixthPowerFree A) (hBf : SixthPowerFree B) : ‖fixedPairRoot A B‖ ≤ 1 := by
  have hoddA := supported_residue_odd (primaryRadical A) (primaryRadical_supported A hA)
  have hoddB := supported_residue_odd (primaryRadical B) (primaryRadical_supported B hB)
  have hphase : ‖MixedCrossSeparation.quadraticRayPair
      (ActualEisensteinCoordinates.residue (primaryRadical A))
      (ActualEisensteinCoordinates.residue (primaryRadical B))‖ = 1 := by
    rw [QuadraticAllOddCRT.quadraticRayPair_eq_sign _ _ hoddA hoddB,
      QuadraticAllOddCRT.quadraticRaySign, ite_eq_left ⟨hoddA, hoddB⟩]
    split_ifs <;> norm_num
  rw [fixedPairRoot, norm_mul, norm_mul, hphase, one_mul]
  exact (mul_le_mul (idealRowHom_norm _ _)
    (local_root_number_product_norm_le_one A B hA hB hAf hBf) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem oppositePoisson_eq_dualBands (A B : Ideal O)
    (hA : Supported A) (hB : Supported B) (hAB : IsCoprime A B) (hne : A ≠ B)
    (hAf : SixthPowerFree A) (hBf : SixthPowerFree B) (W : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X) :
    (∑' z : O, (idealRowHom z A * star (idealRowHom z B)) * W (‖eisEmbedding z‖ ^ 2 / X)) =
      ((X : ℂ) * fixedPairRoot A B * oppositeExcessPhase A B /
        ((Real.sqrt (radicalNorm A) * Real.sqrt (radicalNorm B) : ℝ) : ℂ)) *
          ∑' j, dualBand W X A B j := by
  let f (h : O) : ℂ := star (idealRowHom h A) * idealRowHom h B *
    paperRadialFourier W (dualRadialArgument X A B h)
  have hf : Summable f := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
      (summable_dualRadialFourier_norm A B hA hB W X hX)
    intro h
    dsimp only [f]
    rw [norm_mul, norm_mul, norm_star]
    have hn : ‖idealRowHom h A‖ * ‖idealRowHom h B‖ ≤ 1 :=
      (mul_le_mul (idealRowHom_norm _ _) (idealRowHom_norm _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact mul_le_of_le_one_left (norm_nonneg _) hn
  have hf0 : f 0 = 0 := by
    have he := congrArg (fun z : ℂ => star z) (opposite_row_zero A B hA hB hne)
    simp only [star_mul, star_star, star_zero] at he
    dsimp only [f]
    rw [mul_comm (star (idealRowHom 0 A)), he, zero_mul]
  have hbands : (∑' h, f h) = ∑' j, dualBand W X A B j :=
    tsum_eq_tsum_dyadicRows f hf0 hf
  have hnorm (C : Ideal O) (hC : Supported C) :
      ‖eisEmbedding (primaryRadical C)‖ = Real.sqrt (radicalNorm C) := by
    rw [radicalNorm_eq_generator_sq C hC, Real.sqrt_sq (norm_nonneg _)]
  have h := sixthPowerFree_pair_poisson A B hA hB hAB hAf hBf W X hX
  dsimp only at h
  have ht : (∑' h : O, star (idealRowHom h A * star (idealRowHom h B)) *
        paperRadialFourier W (X * ‖eisEmbedding h‖ ^ 2 /
          ‖eisEmbedding (primaryRadical A * primaryRadical B)‖ ^ 2)) = ∑' h, f h := by
    apply tsum_congr
    intro h
    dsimp only [f]
    rw [dualRadialArgument_eq_embedding X A B hA hB, star_mul, star_star]
    rw [mul_comm (idealRowHom h B)]
  rw [h, ht, hbands, map_mul, norm_mul, hnorm A hA, hnorm B hB, fixedPairRoot, oppositeExcessPhase,
    supportedRadicalGauss, supportedRadicalGauss, dite_eq_left hA, dite_eq_left hB]
  ring

theorem coprimeOffDiagonal_eq_dualBands (W : ℝ → ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hΦ : ∀ t, Φ t = (W t : ℂ)) (hcut : Function.support Φ ⊆ Set.Iic 1)
    (X : ℝ) (hX : 0 < X) (cols : Finset (Ideal O))
    (hs : ∀ A ∈ cols, Supported A) (hf : ∀ A ∈ cols, ∀ P : Ideal O, (normalizedFactors A).count P < 6)
    (coeff : Ideal O → ℂ) :
    coprimeOffDiagonal W X cols coeff =
      ∑ p ∈ cols.offDiag.filter (fun p => IsCoprime p.1 p.2),
        (coeff p.1 * star (coeff p.2)) *
          (((X : ℂ) * fixedPairRoot p.1 p.2 * oppositeExcessPhase p.1 p.2 /
            ((Real.sqrt (radicalNorm p.1) * Real.sqrt (radicalNorm p.2) : ℝ) : ℂ)) *
              ∑' j, dualBand Φ X p.1 p.2 j) := by
  unfold coprimeOffDiagonal
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hoff, hcop⟩ := Finset.mem_filter.mp hp
  obtain ⟨hA, hB, hne⟩ := Finset.mem_offDiag.mp hoff
  rw [GoldbachSexticGcdEnergy.pairContribution, GoldbachSexticGcdEnergy.kernel]
  apply congrArg (fun q : ℂ => (coeff p.1 * star (coeff p.2)) * q)
  let f (z : O) := (idealRowHom z p.1 * star (idealRowHom z p.2)) * Φ (‖eisEmbedding z‖ ^ 2 / X)
  have hsupp : ∀ z ∉ disk X, f z = 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst z
      dsimp only [f]
      rw [opposite_row_zero p.1 p.2 (hs _ hA) (hs _ hB) hne, zero_mul]
    · have hzpos : 0 < rowNorm z := Nat.pos_of_ne_zero (GoldbachSexticLatticeBands.rowNorm_ne_zero hz0)
      have hZX : X < (rowNorm z : ℝ) := by
        by_contra! hle
        exact hz (ConcretePrimeRowBridge.mem_rowNormDisk.mpr ⟨hzpos, (Nat.le_floor_iff hX.le).mpr hle⟩)
      have hratio : 1 < ‖eisEmbedding z‖ ^ 2 / X := by
        have hn : ‖eisEmbedding z‖ ^ 2 = (rowNorm z : ℝ) := eisEmbedding_norm_sq_eq_absNorm_span z
        rw [hn]
        exact (lt_div_iff₀ hX).mpr (by rwa [one_mul])
      have hzero : Φ (‖eisEmbedding z‖ ^ 2 / X) = 0 := by
        by_contra hnot
        exact (not_le_of_gt hratio) (hcut hnot)
      simp only [f, hzero, mul_zero]
  calc
    _ = ∑ z ∈ disk X, f z := by
      apply Finset.sum_congr rfl
      intro z _
      dsimp only [f]
      rw [hΦ, radialWeight, mul_comm]
    _ = ∑' z, f z := (tsum_eq_sum hsupp).symm
    _ = _ := oppositePoisson_eq_dualBands p.1 p.2 (hs _ hA) (hs _ hB) hcop hne
      (sixthPowerFree_of_factor_counts _ (hs _ hA).1 (hf _ hA))
      (sixthPowerFree_of_factor_counts _ (hs _ hB).1 (hf _ hB)) Φ X hX

theorem supported_ideal_radical (A : Ideal O) (hA : Supported A) : Supported A.radical :=
  primaryRadical_span A hA ▸ primaryRadical_supported A hA

def crossedRadicalPhase (A B : Ideal O) : ℂ :=
  GoldbachSexticCrossedDualPhase.crossedIdealPhase
    A.radical (radicalExcess A) B.radical (radicalExcess B)

def crossedPairRoot (A B : Ideal O) : ℂ := fixedPairRoot A B * crossedRadicalPhase A B

theorem crossedPairRoot_norm_le_one (A B : Ideal O) (hA : Supported A) (hB : Supported B)
    (hAf : SixthPowerFree A) (hBf : SixthPowerFree B) : ‖crossedPairRoot A B‖ ≤ 1 := by
  rw [crossedPairRoot, norm_mul, crossedRadicalPhase,
    GoldbachSexticCrossedDualPhase.norm_crossed_ideal_phase _ _ _ _
      (supported_ideal_radical A hA) (radicalExcess_supported A hA)
      (supported_ideal_radical B hB) (radicalExcess_supported B hB), mul_one]
  exact fixedPairRoot_norm_le_one A B hA hB hAf hBf

def crossedDualBand (W : 𝓢(ℝ, ℂ)) (X : ℝ) (A B : Ideal O) (j : ℕ) : ℂ :=
  ∑ h ∈ dyadicRows j,
    star (idealRowHom (CompletedGauss.primaryGenerator (radicalExcess B) * h) A.radical) *
      idealRowHom (CompletedGauss.primaryGenerator (radicalExcess A) * h) B.radical *
      star (idealRowHom h (radicalExcess A)) * idealRowHom h (radicalExcess B) *
      paperRadialFourier W (dualRadialArgument X A B h)

theorem norm_crossedDualBand_le (A B : Ideal O) (W : 𝓢(ℝ, ℂ)) (X : ℝ) (j : ℕ) :
    ‖crossedDualBand W X A B j‖ ≤
      ∑ h ∈ dyadicRows j, ‖paperRadialFourier W (dualRadialArgument X A B h)‖ := by
  unfold crossedDualBand
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro h _
  simp only [norm_mul, norm_star]
  apply mul_le_of_le_one_left (norm_nonneg _)
  refine mul_le_one₀ (mul_le_one₀ (mul_le_one₀ ?_ (norm_nonneg _) ?_) (norm_nonneg _) ?_)
    (norm_nonneg _) ?_ <;> exact idealRowHom_norm _ _

theorem summable_crossedDualBand_norm (A B : Ideal O) (hA : Supported A) (hB : Supported B)
    (W : 𝓢(ℝ, ℂ)) (X : ℝ) (hX : 0 < X) :
    Summable (fun j => ‖crossedDualBand W X A B j‖) := by
  let f (h : O) := ‖paperRadialFourier W (dualRadialArgument X A B h)‖
  have hf : Summable f := summable_dualRadialFourier_norm A B hA hB W X hX
  let g : (Σ j : ℕ, dyadicRows j) → ℝ := fun s => f s.2.val
  have hg : Summable g :=
    (dyadicEquiv.symm.summable_iff (f := fun z : {z : O // z ≠ 0} => f z.val)).mpr
      (hf.subtype (fun z => z ≠ 0))
  have hsum : Summable (fun j => ∑ h ∈ dyadicRows j, f h) := by
    simpa only [g, tsum_fintype, Finset.sum_coe_sort] using hg.sigma' (fun _ => Summable.of_finite)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_crossedDualBand_le A B W X) hsum

theorem oppositeExcessPhase_mul_dualBand (A B : Ideal O) (hA : Supported A) (hB : Supported B)
    (W : 𝓢(ℝ, ℂ)) (X : ℝ) (j : ℕ) :
    oppositeExcessPhase A B * dualBand W X A B j =
      crossedRadicalPhase A B * crossedDualBand W X A B j := by
  have hAprod : A.radical * radicalExcess A = A := by
    rw [← primaryRadical_span A hA]
    exact primaryRadical_mul_excess A hA
  have hBprod : B.radical * radicalExcess B = B := by
    rw [← primaryRadical_span B hB]
    exact primaryRadical_mul_excess B hB
  rw [dualBand, crossedDualBand, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  have hc := GoldbachSexticCrossedDualPhase.crossed_dual_ideal_reciprocity
    A.radical (radicalExcess A) B.radical (radicalExcess B)
    (supported_ideal_radical A hA) (radicalExcess_supported A hA)
    (supported_ideal_radical B hB) (radicalExcess_supported B hB) h
  rw [hAprod, hBprod, ← primaryRadical_eq_primaryGenerator A hA,
    ← primaryRadical_eq_primaryGenerator B hB] at hc
  change (oppositeExcessPhase A B * star (idealRowHom h A)) * idealRowHom h B =
    crossedRadicalPhase A B * _ * _ * _ * _ at hc
  calc
    _ = ((oppositeExcessPhase A B * star (idealRowHom h A)) * idealRowHom h B) *
        paperRadialFourier W (dualRadialArgument X A B h) := by ring
    _ = _ := by rw [hc]; ring

theorem coprimeOffDiagonal_eq_crossedDualBands (W : ℝ → ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hΦ : ∀ t, Φ t = (W t : ℂ)) (hcut : Function.support Φ ⊆ Set.Iic 1)
    (X : ℝ) (hX : 0 < X) (cols : Finset (Ideal O))
    (hs : ∀ A ∈ cols, Supported A) (hf : ∀ A ∈ cols, ∀ P : Ideal O, (normalizedFactors A).count P < 6)
    (coeff : Ideal O → ℂ) :
    coprimeOffDiagonal W X cols coeff =
      ∑ p ∈ cols.offDiag.filter (fun p => IsCoprime p.1 p.2),
        (coeff p.1 * star (coeff p.2)) *
          (((X : ℂ) * crossedPairRoot p.1 p.2 /
            ((Real.sqrt (radicalNorm p.1) * Real.sqrt (radicalNorm p.2) : ℝ) : ℂ)) *
              ∑' j, crossedDualBand Φ X p.1 p.2 j) := by
  rw [coprimeOffDiagonal_eq_dualBands W Φ hΦ hcut X hX cols hs hf coeff]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hA, hB, _⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1
  have hbands : oppositeExcessPhase p.1 p.2 * (∑' j, dualBand Φ X p.1 p.2 j) =
      crossedRadicalPhase p.1 p.2 * (∑' j, crossedDualBand Φ X p.1 p.2 j) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr (oppositeExcessPhase_mul_dualBand p.1 p.2 (hs _ hA) (hs _ hB) Φ X)
  apply congrArg (fun q : ℂ => (coeff p.1 * star (coeff p.2)) * q)
  let c : ℂ := (X : ℂ) * fixedPairRoot p.1 p.2 /
    ((Real.sqrt (radicalNorm p.1) * Real.sqrt (radicalNorm p.2) : ℝ) : ℂ)
  calc
    _ = c * (oppositeExcessPhase p.1 p.2 * (∑' j, dualBand Φ X p.1 p.2 j)) := by
      dsimp only [c]
      ring
    _ = c * (crossedRadicalPhase p.1 p.2 * (∑' j, crossedDualBand Φ X p.1 p.2 j)) := by rw [hbands]
    _ = _ := by dsimp only [c, crossedPairRoot]; ring

theorem coprimeOffDiagonal_eq_tsum_crossedDualBands (W : ℝ → ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hΦ : ∀ t, Φ t = (W t : ℂ)) (hcut : Function.support Φ ⊆ Set.Iic 1)
    (X : ℝ) (hX : 0 < X) (cols : Finset (Ideal O))
    (hs : ∀ A ∈ cols, Supported A) (hf : ∀ A ∈ cols, ∀ P : Ideal O, (normalizedFactors A).count P < 6)
    (coeff : Ideal O → ℂ) :
    coprimeOffDiagonal W X cols coeff =
      ∑' j, ∑ p ∈ cols.offDiag.filter (fun p => IsCoprime p.1 p.2),
        ((coeff p.1 * star (coeff p.2)) * ((X : ℂ) * crossedPairRoot p.1 p.2 /
          ((Real.sqrt (radicalNorm p.1) * Real.sqrt (radicalNorm p.2) : ℝ) : ℂ))) *
            crossedDualBand Φ X p.1 p.2 j := by
  rw [coprimeOffDiagonal_eq_crossedDualBands W Φ hΦ hcut X hX cols hs hf coeff]
  let c (p : Ideal O × Ideal O) : ℂ :=
    (coeff p.1 * star (coeff p.2)) * ((X : ℂ) * crossedPairRoot p.1 p.2 /
      ((Real.sqrt (radicalNorm p.1) * Real.sqrt (radicalNorm p.2) : ℝ) : ℂ))
  let S := cols.offDiag.filter (fun p => IsCoprime p.1 p.2)
  have h : ∀ p ∈ S, Summable (fun j => c p * crossedDualBand Φ X p.1 p.2 j) := by
    intro p hp
    obtain ⟨hA, hB, _⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1
    exact (summable_crossedDualBand_norm p.1 p.2 (hs _ hA) (hs _ hB) Φ X hX).of_norm.mul_left _
  calc
    _ = ∑ p ∈ S, ∑' j, c p * crossedDualBand Φ X p.1 p.2 j := by
      apply Finset.sum_congr rfl
      intro p _
      rw [tsum_mul_left]
      simp only [c, mul_assoc]
    _ = _ := (Summable.tsum_finsetSum h).symm

end
end OAI.DisjointSexticGauss

#print axioms OAI.DisjointSexticGauss.coprimeOffDiagonal_eq_dualBands
#print axioms OAI.DisjointSexticGauss.local_root_number_product_norm_le_one
#print axioms OAI.DisjointSexticGauss.fixedPairRoot_norm_le_one
#print axioms OAI.DisjointSexticGauss.coprimeOffDiagonal_eq_crossedDualBands
#print axioms OAI.DisjointSexticGauss.crossedPairRoot_norm_le_one
#print axioms OAI.DisjointSexticGauss.summable_crossedDualBand_norm
#print axioms OAI.DisjointSexticGauss.coprimeOffDiagonal_eq_tsum_crossedDualBands


/-!
# Independent index sets for the crossed sextic Poisson block

A rectangular index belongs to a side exactly when its reconstructed triple
belongs to that side's original finite set of handles. Each side has its own
mask, so arbitrary kernels can be transported without changing any weights.
-/

namespace GoldbachSexticHandleRectangle
open OAI OAI.ActualEisensteinCubic
open OAI.CanonicalQuadraticSieve hiding O
open OAI.IdealMobiusDivisorSum hiding O
open GoldbachSexticRadicalReindex GoldbachSexticPhaseBins
open UniqueFactorizationMonoid
open scoped BigOperators Classical

noncomputable section
local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

def handlePool (cols common : Finset Id) : Finset RadicalHandle :=
  common.biUnion (handleCols cols)

def sharpProjection (cols common : Finset Id) : Finset Id :=
  (handlePool cols common).image Prod.fst

def quotientProjection (cols common : Finset Id) : Finset Id :=
  (handlePool cols common).image (fun h => h.2.2)

theorem mem_sharpProjection {cols common : Finset Id} {P : Id} :
    P ∈ sharpProjection cols common ↔ ∃ r ∈ common, ∃ U : Id, (P, r, U) ∈ handleCols cols r := by
  constructor
  · intro hp
    obtain ⟨h, hh, hP⟩ := Finset.mem_image.mp hp
    obtain ⟨r, hr, hhr⟩ := Finset.mem_biUnion.mp hh
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hhr
    change (radicalHandle r A).1 = P at hP
    subst P
    exact ⟨r, hr, (radicalHandle r A).2.2, Finset.mem_image.mpr ⟨A, hA, rfl⟩⟩
  · rintro ⟨r, hr, U, h⟩
    exact Finset.mem_image.mpr ⟨(P, r, U), Finset.mem_biUnion.mpr ⟨r, hr, h⟩, rfl⟩

theorem mem_quotientProjection {cols common : Finset Id} {U : Id} :
    U ∈ quotientProjection cols common ↔ ∃ r ∈ common, ∃ P : Id, (P, r, U) ∈ handleCols cols r := by
  constructor
  · intro hu
    obtain ⟨h, hh, hU⟩ := Finset.mem_image.mp hu
    obtain ⟨r, hr, hhr⟩ := Finset.mem_biUnion.mp hh
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hhr
    change (radicalHandle r A).2.2 = U at hU
    subst U
    exact ⟨r, hr, (radicalHandle r A).1, Finset.mem_image.mpr ⟨A, hA, rfl⟩⟩
  · rintro ⟨r, hr, P, h⟩
    exact Finset.mem_image.mpr ⟨(P, r, U), Finset.mem_biUnion.mpr ⟨r, hr, h⟩, rfl⟩

theorem handle_common_eq {cols : Finset Id} {r : Id} {h : RadicalHandle}
    (hh : h ∈ handleCols cols r) : h.2.1 = r := by
  obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hh
  rfl

private def insertCommon (r : Id) : (Id × Id) ↪ RadicalHandle where
  toFun h := (h.1, r, h.2)
  inj' _a _b h := Prod.ext (congrArg (fun x : RadicalHandle => x.1) h) (congrArg (fun x : RadicalHandle => x.2.2) h)

private theorem handleCols_eq_map_rectangle (cols common : Finset Id) (r : Id) (hr : r ∈ common) :
    handleCols cols r =
      (((sharpProjection cols common) ×ˢ (quotientProjection cols common)).filter
        (fun p => (p.1, r, p.2) ∈ handleCols cols r)).map (insertCommon r) := by
  ext h
  constructor
  · intro hh
    have he : (h.1, r, h.2.2) = h := Prod.ext rfl (Prod.ext (handle_common_eq hh).symm rfl)
    refine Finset.mem_map.mpr ⟨(h.1, h.2.2), ?_, he⟩
    have hm : h ∈ handlePool cols common := Finset.mem_biUnion.mpr ⟨r, hr, hh⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_image_of_mem Prod.fst hm
    · exact Finset.mem_image_of_mem (fun h : RadicalHandle => h.2.2) hm
    · change (h.1, r, h.2.2) ∈ handleCols cols r
      rwa [he]
  · intro hh
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hh
    exact (Finset.mem_filter.mp hp).2

/-- A single handle sum becomes a masked sum over the two independent
projections, with the common ideal held fixed. -/
theorem sum_handleCols_eq_projections {M : Type*} [AddCommMonoid M]
    (cols common : Finset Id) (r : Id) (hr : r ∈ common) (F : RadicalHandle → M) :
    (∑ h ∈ handleCols cols r, F h) =
      ∑ P ∈ sharpProjection cols common, ∑ U ∈ quotientProjection cols common,
        if (P, r, U) ∈ handleCols cols r then F (P, r, U) else 0 := by
  conv_lhs => rw [handleCols_eq_map_rectangle cols common r hr]
  rw [Finset.sum_map, Finset.sum_filter, Finset.sum_product]
  rfl

/-- The exact two-sided sum on independent sharp, common, and quotient indices.
The two membership tests apply only to their respective side. -/
theorem sum_handle_pairs_eq_rectangle {M : Type*} [AddCommMonoid M]
    (left right common : Finset Id) (F : Id → RadicalHandle → RadicalHandle → M) :
    (∑ r ∈ common, ∑ hL ∈ handleCols left r, ∑ hR ∈ handleCols right r, F r hL hR) =
      ∑ P ∈ sharpProjection left common, ∑ Q ∈ sharpProjection right common, ∑ r ∈ common,
        ∑ U ∈ quotientProjection left common, ∑ V ∈ quotientProjection right common,
          if (P, r, U) ∈ handleCols left r then
            if (Q, r, V) ∈ handleCols right r then F r (P, r, U) (Q, r, V) else 0
          else 0 := by
  calc
    _ = ∑ r ∈ common, ∑ P ∈ sharpProjection left common, ∑ Q ∈ sharpProjection right common,
        ∑ U ∈ quotientProjection left common, ∑ V ∈ quotientProjection right common,
          if (P, r, U) ∈ handleCols left r then
            if (Q, r, V) ∈ handleCols right r then F r (P, r, U) (Q, r, V) else 0
          else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [sum_handleCols_eq_projections left common r hr]
      simp_rw [sum_handleCols_eq_projections right common r hr]
      apply Finset.sum_congr rfl
      intro P _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro U _
      by_cases hU : (P, r, U) ∈ handleCols left r <;> simp [hU]
    _ = ∑ P ∈ sharpProjection left common, ∑ r ∈ common, ∑ Q ∈ sharpProjection right common,
        ∑ U ∈ quotientProjection left common, ∑ V ∈ quotientProjection right common,
          if (P, r, U) ∈ handleCols left r then
            if (Q, r, V) ∈ handleCols right r then F r (P, r, U) (Q, r, V) else 0
          else 0 := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

def maskedCoeff (cols : Finset Id) (u : RadicalHandle → ℂ) (r P U : Id) : ℂ :=
  if (P, r, U) ∈ handleCols cols r then u (P, r, U) else 0

/-- The crossed kernel has its original value on every occupied pair.
Padding the sides independently makes every other rectangular term zero. -/
theorem crossed_sum_eq_rectangle (left right common : Finset Id)
    (u v : RadicalHandle → ℂ) (F : Id → RadicalHandle → RadicalHandle → ℂ) :
    (∑ r ∈ common, ∑ hL ∈ handleCols left r, ∑ hR ∈ handleCols right r,
        (u hL * star (v hR)) * F r hL hR) =
      ∑ P ∈ sharpProjection left common, ∑ Q ∈ sharpProjection right common, ∑ r ∈ common,
        ∑ U ∈ quotientProjection left common, ∑ V ∈ quotientProjection right common,
          (maskedCoeff left u r P U * star (maskedCoeff right v r Q V)) * F r (P, r, U) (Q, r, V) := by
  rw [sum_handle_pairs_eq_rectangle]
  apply Finset.sum_congr rfl
  intro P _
  apply Finset.sum_congr rfl
  intro Q _
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro U _
  apply Finset.sum_congr rfl
  intro V _
  by_cases hL : (P, r, U) ∈ handleCols left r <;>
    by_cases hR : (Q, r, V) ∈ handleCols right r <;> simp [maskedCoeff, hL, hR]

theorem crossed_mobius_sum_eq_rectangle (left right : Finset Id)
    (leftCoeff rightCoeff : Id → ℂ) (F : Id → RadicalHandle → RadicalHandle → ℂ) :
    let common := sharedRadicalDivisors left right
    (∑ r ∈ common, ∑ hL ∈ handleCols left r, ∑ hR ∈ handleCols right r,
        (moebius r : ℂ) * ((leftCoeff (restore hL) * star (rightCoeff (restore hR))) * F r hL hR)) =
      ∑ P ∈ sharpProjection left common, ∑ Q ∈ sharpProjection right common, ∑ r ∈ common,
        ∑ U ∈ quotientProjection left common, ∑ V ∈ quotientProjection right common,
          (moebius r : ℂ) *
            ((maskedCoeff left (leftCoeff ∘ restore) r P U *
              star (maskedCoeff right (rightCoeff ∘ restore) r Q V)) * F r (P, r, U) (Q, r, V)) := by
  let common := sharedRadicalDivisors left right
  have h := crossed_sum_eq_rectangle left right common (leftCoeff ∘ restore) (rightCoeff ∘ restore)
    (fun r hL hR => (moebius r : ℂ) * F r hL hR)
  simpa only [Function.comp_apply, mul_left_comm] using h


/-- This is the outer-weight form used immediately after the finite
Möbius expansion of coprimality. -/
theorem crossed_mobius_outer_sum_eq_rectangle (left right : Finset Id)
    (leftCoeff rightCoeff : Id → ℂ) (F : Id → RadicalHandle → RadicalHandle → ℂ) :
    let common := sharedRadicalDivisors left right
    (∑ r ∈ common, (moebius r : ℂ) * ∑ hL ∈ handleCols left r, ∑ hR ∈ handleCols right r,
        (leftCoeff (restore hL) * star (rightCoeff (restore hR))) * F r hL hR) =
      ∑ P ∈ sharpProjection left common, ∑ Q ∈ sharpProjection right common, ∑ r ∈ common,
        ∑ U ∈ quotientProjection left common, ∑ V ∈ quotientProjection right common,
          (moebius r : ℂ) *
            ((maskedCoeff left (leftCoeff ∘ restore) r P U *
              star (maskedCoeff right (rightCoeff ∘ restore) r Q V)) * F r (P, r, U) (Q, r, V)) := by
  simpa only [Finset.mul_sum] using crossed_mobius_sum_eq_rectangle left right leftCoeff rightCoeff F

theorem exists_handle_of_mem_divisorPool {cols : Finset Id} {r : Id}
    (hcols : ∀ A ∈ cols, Supported A) (hr : r ∈ radicalDivisorPool cols) :
    ∃ P U : Id, (P, r, U) ∈ handleCols cols r := by
  obtain ⟨A, hA, hrA⟩ := Finset.mem_biUnion.mp hr
  have hA0 : A.radical ≠ 0 := fun h => (hcols A hA).1
    (le_bot_iff.mp (Ideal.le_radical.trans_eq h))
  have hd := (mem_idealDivisors hA0).mp hrA
  exact ⟨(radicalHandle r A).1, (radicalHandle r A).2.2,
    Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hd⟩, rfl⟩⟩


theorem sharpProjection_supported {cols common : Finset Id} {P : Id}
    (hcols : ∀ A ∈ cols, Supported A) (hp : P ∈ sharpProjection cols common) : Supported P := by
  obtain ⟨_, _, _, h⟩ := mem_sharpProjection.mp hp
  exact (handleCols_supported_squarefree hcols h).1

theorem quotientProjection_supported {cols common : Finset Id} {U : Id}
    (hcols : ∀ A ∈ cols, Supported A) (hu : U ∈ quotientProjection cols common) : Supported U := by
  obtain ⟨_, _, _, h⟩ := mem_quotientProjection.mp hu
  exact (handleCols_supported_squarefree hcols h).2.2.1

theorem quotientProjection_squarefree {cols common : Finset Id} {U : Id}
    (hcols : ∀ A ∈ cols, Supported A) (hu : U ∈ quotientProjection cols common) : Squarefree U := by
  obtain ⟨_, _, _, h⟩ := mem_quotientProjection.mp hu
  exact (handleCols_supported_squarefree hcols h).2.2.2.2.1

theorem sharedDivisor_supported_squarefree {left right : Finset Id} {r : Id}
    (hleft : ∀ A ∈ left, Supported A) (hr : r ∈ sharedRadicalDivisors left right) :
    Supported r ∧ Squarefree r := by
  obtain ⟨P, U, h⟩ := exists_handle_of_mem_divisorPool hleft (Finset.mem_inter.mp hr).1
  have hs := handleCols_supported_squarefree hleft h
  exact ⟨hs.2.1, hs.2.2.2.1⟩

private theorem absNorm_pos_of_supported (I : Id) (hI : Supported I) : 0 < N[I] := by
  exact_mod_cast Nat.pos_iff_ne_zero.mpr (fun h => hI.1 (Ideal.absNorm_eq_zero_iff.mp h))

private theorem absNorm_one_le_of_supported (I : Id) (hI : Supported I) : 1 ≤ N[I] := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => hI.1 (Ideal.absNorm_eq_zero_iff.mp h))

/-- An occupied rectangle entry inherits the two original norm bins and
the exact quotient window for its common ideal. -/
theorem handle_bin_windows {B : ℝ} (hB : 0 < B) {cols : Finset Id} {k : BinKey}
    (hcols : ∀ A ∈ cols, Supported A)
    (hdyad : ∀ A ∈ cols, N[A] ∈ Set.Icc B (2 * B))
    {r P U : Id} (h : (P, r, U) ∈ handleCols (binCols B cols k) r) :
    N[P] ∈ Set.Icc (excessScale k) (2 * excessScale k) ∧
      N[r * U] ∈ Set.Icc (radicalScale B k) (2 * radicalScale B k) ∧
      N[U] ∈ Set.Icc (radicalScale B k / N[r]) (2 * radicalScale B k / N[r]) := by
  have hs (A : Id) (hA : A ∈ binCols B cols k) : Supported A :=
    hcols A (Finset.mem_filter.mp hA).1
  obtain ⟨hA, _, hsharp, hradical⟩ := handleCols_spec hs h
  obtain ⟨hP, hRU⟩ := binCols_windows hB hcols hdyad hA
  change OAI.DisjointSexticGauss.radicalExcess (restore (P, r, U)) = P at hsharp
  change (restore (P, r, U)).radical = r * U at hradical
  rw [hsharp] at hP
  rw [hradical] at hRU
  refine ⟨hP, hRU, ?_⟩
  have hr : 0 < N[r] := absNorm_pos_of_supported r (handleCols_supported_squarefree hs h).2.1
  rw [map_mul, Nat.cast_mul] at hRU
  refine ⟨(div_le_iff₀ hr).mpr ?_, (le_div_iff₀ hr).mpr ?_⟩
  · simpa only [mul_comm N[U] N[r]] using hRU.1
  · simpa only [mul_comm N[U] N[r]] using hRU.2

theorem sharpProjection_bin_window {B : ℝ} (hB : 0 < B) {cols common : Finset Id} {k : BinKey}
    (hcols : ∀ A ∈ cols, Supported A)
    (hdyad : ∀ A ∈ cols, N[A] ∈ Set.Icc B (2 * B))
    {P : Id} (hp : P ∈ sharpProjection (binCols B cols k) common) :
    N[P] ∈ Set.Icc (excessScale k) (2 * excessScale k) := by
  obtain ⟨_, _, _, hh⟩ := mem_sharpProjection.mp hp
  exact (handle_bin_windows hB hcols hdyad hh).1

theorem quotientProjection_bin_window {B R : ℝ} (hB : 0 < B) (hR : 0 < R)
    {cols common : Finset Id} {k : BinKey}
    (hcols : ∀ A ∈ cols, Supported A)
    (hdyad : ∀ A ∈ cols, N[A] ∈ Set.Icc B (2 * B))
    (hcommon : ∀ r ∈ common, N[r] ∈ Set.Icc R (2 * R))
    {U : Id} (hu : U ∈ quotientProjection (binCols B cols k) common) :
    N[U] ∈ Set.Icc (radicalScale B k / (2 * R)) (2 * radicalScale B k / R) := by
  obtain ⟨r, hr, P, hh⟩ := mem_quotientProjection.mp hu
  have hs := (radicalScale_pos hB k).le
  have hw := (handle_bin_windows hB hcols hdyad hh).2.2
  exact ⟨(div_le_div_of_nonneg_left hs (hR.trans_le (hcommon r hr).1) (hcommon r hr).2).trans hw.1,
    hw.2.trans (div_le_div_of_nonneg_left (by positivity) hR (hcommon r hr).1)⟩

theorem divisorPool_bin_norm_le {B : ℝ} (hB : 0 < B) {cols : Finset Id} {k : BinKey}
    (hcols : ∀ A ∈ cols, Supported A)
    (hdyad : ∀ A ∈ cols, N[A] ∈ Set.Icc B (2 * B))
    {r : Id} (hr : r ∈ radicalDivisorPool (binCols B cols k)) :
    N[r] ≤ 2 * radicalScale B k := by
  have hs (A : Id) (hA : A ∈ binCols B cols k) : Supported A :=
    hcols A (Finset.mem_filter.mp hA).1
  obtain ⟨P, U, hh⟩ := exists_handle_of_mem_divisorPool hs hr
  have hu := (handleCols_supported_squarefree hs hh).2.2.1
  have hw := (handle_bin_windows hB hcols hdyad hh).2.1.2
  rw [map_mul, Nat.cast_mul] at hw
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (absNorm_one_le_of_supported U hu)).trans hw

/-- An inactive column can have ratio one, since its independently padded
coefficient is zero. Active ratios are the original radical ratios. -/
def paddedRadicalRatio (cols : Finset Id) (S : ℝ) (r P U : Id) : ℝ :=
  if (P, r, U) ∈ handleCols cols r then N[r * U] / S else 1

theorem paddedRadicalRatio_bin_window {B : ℝ} (hB : 0 < B) {cols : Finset Id} {k : BinKey}
    (hcols : ∀ A ∈ cols, Supported A)
    (hdyad : ∀ A ∈ cols, N[A] ∈ Set.Icc B (2 * B)) (r P U : Id) :
    paddedRadicalRatio (binCols B cols k) (radicalScale B k) r P U ∈ Set.Icc (1 : ℝ) 2 := by
  by_cases hh : (P, r, U) ∈ handleCols (binCols B cols k) r
  · rw [paddedRadicalRatio, ite_eq_left hh]
    have hs := radicalScale_pos hB k
    have hw := (handle_bin_windows hB hcols hdyad hh).2.1
    exact ⟨(le_div_iff₀ hs).mpr (by simpa only [one_mul] using hw.1), (div_le_iff₀ hs).mpr hw.2⟩
  · rw [paddedRadicalRatio, ite_eq_right hh]
    exact ⟨le_rfl, by norm_num⟩

/-- Every product used by the rectangular Side column map is a label in this
finite set, even when its associated coefficient will be zero. -/
def labelHull (cols common : Finset Id) : Finset Id :=
  (((sharpProjection cols common) ×ˢ common) ×ˢ (quotientProjection cols common)).image
    (fun p => p.1.1 * p.1.2 * p.2)

theorem mul_mem_labelHull {cols common : Finset Id} {P r U : Id}
    (hP : P ∈ sharpProjection cols common) (hr : r ∈ common)
    (hU : U ∈ quotientProjection cols common) : P * r * U ∈ labelHull cols common :=
  Finset.mem_image.mpr ⟨((P, r), U), Finset.mem_product.mpr
    ⟨Finset.mem_product.mpr ⟨hP, hr⟩, hU⟩, rfl⟩

def padOriginalCoeff (cols : Finset Id) (coeff : Id → ℂ) (A : Id) : ℂ :=
  if A ∈ cols then coeff A else 0

theorem padOriginalCoeff_handle {cols : Finset Id} (hcols : ∀ A ∈ cols, Supported A)
    (coeff : Id → ℂ) {r P U : Id} (hh : (P, r, U) ∈ handleCols cols r) :
    padOriginalCoeff cols coeff (P * r * U) = coeff (restore (P, r, U)) := by
  have hrest : restore (P, r, U) = P * r * U := by
    unfold restore handleRadical
    exact mul_comm (r * U) P |>.trans (mul_assoc P r U).symm
  rw [← hrest, padOriginalCoeff, ite_eq_left (handleCols_spec hcols hh).1]

theorem labelHull_coeff_mass_le (cols common : Finset Id) (coeff : Id → ℂ) :
    (∑ A ∈ labelHull cols common, ‖padOriginalCoeff cols coeff A‖ ^ 2) ≤ ∑ A ∈ cols, ‖coeff A‖ ^ 2 := by
  have he : (labelHull cols common).filter (fun A => A ∈ cols) = cols ∩ labelHull cols common := by
    ext A
    simp [and_comm]
  have hm : (∑ A ∈ labelHull cols common, ‖padOriginalCoeff cols coeff A‖ ^ 2) =
      ∑ A ∈ cols ∩ labelHull cols common, ‖coeff A‖ ^ 2 := by
    rw [← he, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro A _
    by_cases hh : A ∈ cols <;> simp [padOriginalCoeff, hh]
  rw [hm]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun _ _ _ => sq_nonneg _)

theorem labelHull_supported {cols common : Finset Id} {I : Id}
    (hcols : ∀ A ∈ cols, Supported A) (hcommon : ∀ r ∈ common, Supported r)
    (hI : I ∈ labelHull cols common) : Supported I := by
  obtain ⟨⟨⟨P, r⟩, U⟩, hp, rfl⟩ := Finset.mem_image.mp hI
  obtain ⟨h1, hU⟩ := Finset.mem_product.mp hp
  obtain ⟨hP, hr⟩ := Finset.mem_product.mp h1
  exact (supported_mul_iff _ _).mpr
    ⟨(supported_mul_iff _ _).mpr ⟨sharpProjection_supported hcols hP, hcommon r hr⟩,
      quotientProjection_supported hcols hU⟩

/-- On a common-ideal dyad the full rectangular label hull has the same
linear scale as the original columns. The factor eight includes padding. -/
theorem labelHull_bin_norm_le {B R : ℝ} (hB : 0 < B) (hR : 0 < R)
    {cols common : Finset Id} {k : BinKey}
    (hcols : ∀ A ∈ cols, Supported A)
    (hdyad : ∀ A ∈ cols, N[A] ∈ Set.Icc B (2 * B))
    (hcommon : ∀ r ∈ common, N[r] ∈ Set.Icc R (2 * R))
    {I : Id} (hI : I ∈ labelHull (binCols B cols k) common) : N[I] ≤ 8 * B := by
  obtain ⟨⟨⟨P, r⟩, U⟩, hp, rfl⟩ := Finset.mem_image.mp hI
  obtain ⟨h1, hU⟩ := Finset.mem_product.mp hp
  obtain ⟨hP, hr⟩ := Finset.mem_product.mp h1
  have hs := radicalScale_pos hB k
  have hq := excessScale_pos k
  have hPS : excessScale k * radicalScale B k ≤ B := by
    rcases radicalScale_choices B k with h | h
    · rw [h]
      have he : excessScale k * (B / (2 * excessScale k)) = B / 2 := by
        field_simp [hq.ne']
      rw [he]
      linarith
    · rw [h]
      have he : excessScale k * (2 * (B / (2 * excessScale k))) = B := by
        field_simp [hq.ne']
      rw [he]
  have hp' := (sharpProjection_bin_window hB hcols hdyad hP).2
  have hu' := (quotientProjection_bin_window hB hR hcols hdyad hcommon hU).2
  have hr' := (hcommon r hr).2
  change N[P * r * U] ≤ 8 * B
  rw [map_mul, map_mul, Nat.cast_mul, Nat.cast_mul]
  calc
    _ ≤ (2 * excessScale k) * (2 * R) * (2 * radicalScale B k / R) := by
      gcongr
    _ = 8 * (excessScale k * radicalScale B k) := by
      field_simp [hR.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hPS (by norm_num)

end
end GoldbachSexticHandleRectangle

#print axioms GoldbachSexticHandleRectangle.sum_handle_pairs_eq_rectangle
#print axioms GoldbachSexticHandleRectangle.crossed_mobius_sum_eq_rectangle
#print axioms GoldbachSexticHandleRectangle.handle_bin_windows
#print axioms GoldbachSexticHandleRectangle.quotientProjection_bin_window
#print axioms GoldbachSexticHandleRectangle.paddedRadicalRatio_bin_window
#print axioms GoldbachSexticHandleRectangle.labelHull_coeff_mass_le
#print axioms GoldbachSexticHandleRectangle.labelHull_bin_norm_le
#print axioms GoldbachSexticHandleRectangle.crossed_mobius_outer_sum_eq_rectangle


open scoped BigOperators Classical SchwartzMap
open OAI.ActualEisensteinCubic (O)
open OAI.CanonicalQuadraticSieve (Supported supported_primaryGenerator_ne_zero)
open OAI.CompletedGauss (primaryGenerator primaryGenerator_spec)
open OAI.ConcretePrimeRowBridge (rowNormDisk mem_rowNormDisk)
open OAI.CanonicalRowCompletion (idealRowHom)
open GoldbachSexticCrossedFourierBlock
open GoldbachSexticActualCrossedSide (idealSide ideal_side_bounds)
open GoldbachSexticLatticeBands (rowNorm rowNorm_ne_zero row_ne_zero_of_norm_pos)
open GoldbachSexticPoissonDyads (combined_ideal_row_window inverse_sqrt_ideal_twist_norm_sq_le ratio_mem_Icc)
open OAI.EisensteinSchwartzPoisson (paperRadialFourier)

namespace GoldbachSexticActualBand

abbrev Id := Ideal O

noncomputable def coefficientTwist {γ : Type*} (Cols : Finset Id)
    (P r : γ → Id) (active : γ × Cols → Prop) (g : Id → ℂ) (x : γ × Cols) : ℂ :=
  if active x then g (P x.1 * r x.1 * x.2.val) /
    (Real.sqrt (Ideal.absNorm (r x.1 * x.2.val) : ℝ) : ℂ) else 0

noncomputable def coefficientRatio {γ : Type*} (Cols : Finset Id)
    (r : γ → Id) (active : γ × Cols → Prop) (S : ℝ) (x : γ × Cols) : ℝ :=
  if active x then (Ideal.absNorm (r x.1 * x.2.val) : ℝ) / S else 1

theorem coefficient_twist_and_ratio {γ : Type*} (Cols : Finset Id) (P r : γ → Id)
    (active : γ × Cols → Prop) (g : Id → ℂ) (hg : ∀ A, ‖g A‖ ≤ 1)
    {B V S : ℝ} (hB : 0 < B) (hV : 0 < V) (hS : 0 < S)
    (hP : ∀ x, active x → (Ideal.absNorm (P x.1) : ℝ) ∈ Set.Icc V (2 * V))
    (hBdyad : ∀ x, active x → (Ideal.absNorm (P x.1 * r x.1 * x.2.val) : ℝ) ∈ Set.Icc B (2 * B))
    (hSdyad : ∀ x, active x → (Ideal.absNorm (r x.1 * x.2.val) : ℝ) ∈ Set.Icc S (2 * S)) :
    (∀ x, ‖coefficientTwist Cols P r active g x‖ ^ 2 ≤ 2 * V / B) ∧
      (∀ x, 1 ≤ coefficientRatio Cols r active S x ∧ coefficientRatio Cols r active S x ≤ 2) := by
  constructor
  · intro x
    by_cases ha : active x
    · simp only [coefficientTwist, ite_eq_left ha]
      exact inverse_sqrt_ideal_twist_norm_sq_le hB hV (hP x ha) (hBdyad x ha) (mul_assoc ..) (hg _)
    · simp only [coefficientTwist, ite_eq_right ha, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      positivity
  · intro x
    by_cases ha : active x
    · simpa only [coefficientRatio, ite_eq_left ha] using Set.mem_Icc.mp (ratio_mem_Icc hS (hSdyad x ha))
    · simp [coefficientRatio, ha]

theorem crossed_element_in_disk {P : Id} {h : O} (hP : Supported P)
    {V K : ℝ} (hV : 0 < V) (hK : 0 < K)
    (hPv : (Ideal.absNorm P : ℝ) ∈ Set.Icc V (2 * V))
    (hh : (rowNorm h : ℝ) ∈ Set.Icc K (2 * K)) :
    primaryGenerator P * h ∈ rowNormDisk ⌊4 * V * K⌋₊ := by
  have hPG := supported_primaryGenerator_ne_zero P hP
  have hspan : Ideal.span {primaryGenerator P * h} = P * Ideal.span {h} := by
    rw [← Ideal.span_singleton_mul_span_singleton, (primaryGenerator_spec P hPG).1]
  have hnorm := combined_ideal_row_window hV hK hPv hh
  rw [mem_rowNormDisk, hspan]
  refine ⟨?_, ?_⟩
  · exact_mod_cast (mul_pos hV hK).trans_le hnorm.1
  · exact Nat.le_floor hnorm.2

theorem divisor_caps (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      (∀ Z : ℝ, 0 ≤ Z → ∀ z : rowNormDisk ⌊Z⌋₊,
        ((OAI.IdealMobiusDivisorSum.idealDivisors (Ideal.span {z.val})).card : ℝ) ≤ C * Z ^ ε) ∧
      (∀ B : ℝ, 0 ≤ B → ∀ I : Id, I ≠ 0 → (Ideal.absNorm I : ℝ) ≤ B →
        ((OAI.IdealMobiusDivisorSum.idealDivisors I).card : ℝ) ^ 2 ≤ C * B ^ ε) := by
  obtain ⟨C₁, hC₁, hc₁⟩ := OAI.IdealDivisorBound.ideal_divisor_small_power ε hε
  obtain ⟨C₂, hC₂, hc₂⟩ := GoldbachSexticCrossedEnergy.ideal_divisor_fiber_bounds ε hε
  refine ⟨max C₁ C₂, hC₁.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro Z hZ z
    have hz := mem_rowNormDisk.mp z.property
    have hspan : (Ideal.span {z.val} : Id) ≠ 0 := by
      exact (Ideal.absNorm_eq_zero_iff).not.mp hz.1.ne'
    have hN : (Ideal.absNorm (Ideal.span {z.val}) : ℝ) ≤ Z :=
      (Nat.cast_le.mpr hz.2).trans (Nat.floor_le hZ)
    exact (hc₁ _ hspan).trans (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow (by positivity) hN hε.le) (by positivity) (hC₁.le.trans (le_max_left _ _)))
  · intro B hB I hI hN
    exact (hc₂ I hI).trans (mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow (by positivity) hN hε.le) (by positivity) (hC₂.le.trans (le_max_right _ _)))

theorem ideal_band_side_bounds (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι γ : Type*} [Fintype ι] [Fintype γ]
      (Cols Labels : Finset Id) (group : ι → γ) (opposite : ι → Id) (dual : ι → O)
      (P r : γ → Id) (active : γ × Cols → Prop) (g : Id → ℂ) (conj : Bool)
      (B V U S K M L : ℝ),
      ∀ (hB : 0 < B) (hV : 0 < V) (hU : 0 < U) (hS : 0 < S) (hK : 0 < K),
      0 ≤ M → 0 ≤ L →
      ∀ (hOpp : ∀ i, Supported (opposite i))
        (hOppWindow : ∀ i, (Ideal.absNorm (opposite i) : ℝ) ∈ Set.Icc U (2 * U))
        (hDualWindow : ∀ i, (rowNorm (dual i) : ℝ) ∈ Set.Icc K (2 * K))
        (hLabel : ∀ x : γ × Cols, P x.1 * r x.1 * x.2.val ∈ Labels),
      (Function.Injective (fun i => (group i, opposite i, dual i))) →
      (Function.Injective (fun x : γ × Cols => (P x.1, r x.1, x.2.val))) →
      (∀ x, P x ≠ 0) → (∀ x, r x ≠ 0) →
      (∀ j : Labels, j.val ≠ 0 ∧ (Ideal.absNorm j.val : ℝ) ≤ L) →
      (∀ A, ‖g A‖ ≤ 1) →
      (∀ x, active x → (Ideal.absNorm (P x.1) : ℝ) ∈ Set.Icc V (2 * V)) →
      (∀ x, active x → (Ideal.absNorm (P x.1 * r x.1 * x.2.val) : ℝ) ∈ Set.Icc B (2 * B)) →
      (∀ x, active x → (Ideal.absNorm (r x.1 * x.2.val) : ℝ) ∈ Set.Icc S (2 * S)) →
      (∀ v : Cols → ℂ, (∑ z : rowNormDisk ⌊4 * U * K⌋₊,
        ‖∑ j : Cols, idealRowHom z.val j.val * v j‖ ^ 2) ≤ M * ∑ j, ‖v j‖ ^ 2) →
      let rows := rowNormDisk ⌊4 * U * K⌋₊
      let hm i := crossed_element_in_disk (hOpp i) hU hK (hOppWindow i) (hDualWindow i)
      let side := idealSide rows Cols Labels group opposite dual P r hm hLabel
        (coefficientTwist Cols P r active g) (coefficientRatio Cols r active S) conj
      ∃ b : SideBounds side, b.energyFactor = (C * (4 * U * K) ^ ε) * M * (2 * V / B) * (C * L ^ ε) := by
  obtain ⟨C, hC, hRD, hCD⟩ := divisor_caps ε hε
  refine ⟨C, hC, ?_⟩
  intro ι γ instι instγ Cols Labels group opposite dual P r active g conj B V U S K M L
    hB hV hU hS hK hM hL hOpp hOppWindow hDualWindow hLabel hRowKey hLabelKey hP hR hLabels hg
    hPWindow hBWindow hSWindow hOperator
  obtain ⟨hTwist, hRatio⟩ := coefficient_twist_and_ratio Cols P r active g hg hB hV hS hPWindow hBWindow hSWindow
  have hz : 0 ≤ 4 * U * K := by positivity
  exact ideal_side_bounds (rowNormDisk ⌊4 * U * K⌋₊) Cols Labels group opposite dual P r
    (fun i => crossed_element_in_disk (hOpp i) hU hK (hOppWindow i) (hDualWindow i)) hLabel
    (coefficientTwist Cols P r active g) (coefficientRatio Cols r active S) conj
    hRowKey hLabelKey (fun i => supported_primaryGenerator_ne_zero _ (hOpp i)) hP hR
    (fun z => row_ne_zero_of_norm_pos (mem_rowNormDisk.mp z.property).1) (fun j => (hLabels j).1)
    _ _ M _ (by positivity) (by positivity) hM (by positivity)
    (hRD _ hz) (fun j => hCD L hL j.val (hLabels j).1 (hLabels j).2) hOperator hTwist hRatio

end GoldbachSexticActualBand

#print axioms GoldbachSexticActualBand.coefficient_twist_and_ratio
#print axioms GoldbachSexticActualBand.crossed_element_in_disk
#print axioms GoldbachSexticActualBand.divisor_caps
#print axioms GoldbachSexticActualBand.ideal_band_side_bounds
