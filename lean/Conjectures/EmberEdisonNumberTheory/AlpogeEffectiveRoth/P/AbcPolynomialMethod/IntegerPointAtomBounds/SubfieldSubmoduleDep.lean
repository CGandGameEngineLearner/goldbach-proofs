import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.ExplicitBounds2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.RangeEqOne
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction

noncomputable section
namespace ExplicitBounds.IntegerPointReduction
open ArithmeticProofFramework Arithmetic Arithmetic.E ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable {ι φ : Type} {s : ℕ}

section general

variable {p : ℕ} [Fact p.Prime]

private theorem coeffTruncatedWittVectorGt {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    {n : ℕ} {z w : Pt p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : idealMvPowerSeries K (fun _ : ι => n)) : ev K (fun _ : ι => n) z P = ev K (fun _ : ι => n) w P := by
  unfold ev
  congr 2
  funext v
  simpa [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)

private theorem depIdentity_18 {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {naturalInProof_37 : ι' → ℕ}
    (z : Pt p ι' K) (R : Pt p ι (idealMvPowerSeries K naturalInProof_37)) (P : idealMvPowerSeries K dep) :
    ev K naturalInProof_37 z (ev K dep R P) = ev K dep (Pt.map (ev K naturalInProof_37 z).toRingHom R) P := by
  change (ev K naturalInProof_37 z).comp (aeval fun v : elimInr dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [ev, Pt.map, WittVector.map_coeff]
  rfl

end general

section scale

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def weierstrassCurveToAffine_3 (n k : ℕ) (τ : ι → ℝ) (c : K) (x : Pt p (ExplicitBoundsCarrier_3 ι φ s) K) :
    Pt p (ExplicitBoundsCarrier_3 ι φ s) K :=
  fun v => WittVector.teichmuller p (c⁻¹ ^ inlInr_45 n k τ v) * x v

private theorem coeffEqInlInr (n k : ℕ) (τ : ι → ℝ) (c : K) (x : Pt p (ExplicitBoundsCarrier_3 ι φ s) K)
    (v : ExplicitBoundsCarrier_3 ι φ s) (j : ℕ) :
    (weierstrassCurveToAffine_3 n k τ c x v).coeff j = c⁻¹ ^ (inlInr_45 n k τ v * p ^ j) * (x v).coeff j := by
  rw [weierstrassCurveToAffine_3, WittVectorDegrees.wittVectorEqCoeff, ← pow_mul]

private theorem monomialEqProd_4 {n : ℕ} (k : ℕ) (τ : ι → ℝ) (c : K)
    (x : Pt p (ExplicitBoundsCarrier_3 ι φ s) K) (b : ProjectiveVarietiesCondition (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) (r : K) :
    ev K _ (weierstrassCurveToAffine_3 n k τ c x) (monomial b r) =
      c⁻¹ ^ prodInProof p n k τ b * ev K _ x (monomial b r) := by
  simp only [ev, aeval_monomial, coeffEqInlInr, mul_pow, Finsupp.prod_mul]
  have hw : (b.prod fun v e => (c⁻¹ ^ (inlInr_45 n k τ v.1.1 * p ^ v.1.2)) ^ e) =
      c⁻¹ ^ prodInProof p n k τ b := by
    simp only [prodInProof, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, smul_eq_mul,
      ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hw]
  ring

private theorem supportMonomialIdentity_35 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ)
    (c : K) (x : Pt p (ExplicitBoundsCarrier_3 ι φ s) K) (F : idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n))
    (hF : ∀ a ∈ F.support, prodInProof p n k τ a ≤ N) :
    ev K _ (weierstrassCurveToAffine_3 n k τ c x) (supportMonomial_25 p K n k hn τ N F) =
      c⁻¹ ^ N * ev K _ x (supportMonomial_25 p K n k hn τ N F) := by
  rw [supportMonomial_25, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hw : prodInProof p n k τ (a + Finsupp.single (inlInr_27 n hn) (N -
      prodInProof p n k τ a)) = N := by
    rw [prodInProof, map_add, ← prodInProof, Finsupp.weight_single, smul_eq_mul]
    change _ + _ * (1 * p ^ 0) = N
    rw [pow_zero, mul_one, mul_one, Nat.add_sub_cancel' (hF a ha)]
  rw [monomialEqProd_4, hw]

omit [Fact p.Prime] in
private theorem supportMonomialIdentity_32 {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ)
    (x : Pt p (ExplicitBoundsCarrier_3 ι φ s) K) (hx : (x inrInl_7).coeff 0 = 1)
    (F : idealMvPowerSeries K (fun _ : ExplicitBoundsCarrier_3 ι φ s => n)) :
    ev K _ x (supportMonomial_25 p K n k hn τ N F) = ev K _ x F := by
  conv_rhs => rw [F.as_sum]
  rw [supportMonomial_25, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_one (F.coeff a), ← monomial_mul_monomial, map_mul, mul_one]
  simp only [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_single_index, pow_zero]
  change _ * (x inrInl_7).coeff 0 ^ _ = _
  rw [hx, one_pow, mul_one]

end scale

section surjectiveEqCoeff

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem wittVectorTruncate_4 {n : ℕ} (x : Pt p (ExplicitBoundsCarrier_3 ι φ s) K)
    (hx : (x inrInl_7).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (wittVector_53 (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x inrInl_7) ∧
      WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (wittVector_53 (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K :=
    WittVector.mk p fun j => if j + 1 < n then (x inrInl_7).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (ev K _ x).toRingHom (wittVector_53 (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext (_ | j)
    · simp [wittVector_53, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.map_coeff, WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [wittVector_53, hy, WittVector.coeff_mk, Nat.succ_pos, h, and_self, ↓reduceDIte,
          ↓reduceIte]
        exact aeval_X _ _
      · simp [wittVector_53, hy, h]
  refine ⟨?_, by rw [hV, ← map_pow, wittVectorEqZero_3]⟩
  rw [hV, ← map_one (WittVector.truncate n), ← map_add]
  refine TruncatedWittVector.ext fun i => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
  · rcases i with ⟨_ | i, hi⟩
    · simp [WittVector.verschiebung_coeff_zero, hx]
    · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
  · rintro (_ | j)
    · exact Or.inr (WittVector.verschiebung_coeff_zero _)
    · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))

private theorem wittVectorGtInl {n : ℕ} (k : ℕ) (τ : ι → ℝ)
    (x : Pt p (ExplicitBoundsCarrier_3 ι φ s) K) (hx : (x inrInl_7).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (ev K _ x).toRingHom
        (aevalIdentity p (fun _ : ExplicitBoundsCarrier_3 ι φ s => n) K (Sum.inl l) *
          wittVector_48 (ι := ι) (φ := φ) (s := s) p K n (explicitBounds_20 n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧
      WittVector.truncate n (x inrInl_7) ^ explicitBounds_20 n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := wittVectorTruncate_4 (n := n) x hx
  refine ⟨_, ?_, h1 ▸ rangeEqOne hmn _⟩
  rw [map_mul, map_mul]
  congr 1
  · refine TruncatedWittVector.ext fun i => ?_
    simp only [WittVector.coeff_truncate, WittVector.map_coeff, aevalIdentity, WittVector.coeff_mk,
      i.2, ↓reduceDIte]
    exact aeval_X _ _
  · simp only [wittVector_48, map_sum, map_mul, map_intCast, map_pow]

end surjectiveEqCoeff

private theorem prodLePow_15 {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) (k : ℕ)
    (τ : ι → ℝ) (E : ℕ) (a : ProjectiveVarietiesCondition (fun _ : ExplicitBoundsCarrier_3 ι φ s => n))
    (h : asIdealEqP p (lexInProof n k τ) a ≤ E) : prodInProof p n k τ a ≤ p ^ (n - 1) * E := by
  have hp : (p : ℝ) ≠ 0 := mod_cast (Fact.out : p.Prime).ne_zero
  have key : (prodInProof p n k τ a : ℝ) = (p : ℝ) ^ (n - 1) * asIdealEqP p (lexInProof n k τ) a := by
    simp only [prodInProof, asIdealEqP, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    obtain ⟨⟨l | _ | _, j⟩, hj⟩ := v <;>
    · simp only [lexInProof, inlInr_45, natDegreeBound]
      rw [show (p : ℝ) ^ n = p ^ (n - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hn]]
      field_simp
      push_cast
      ring
  exact_mod_cast key ▸ mul_le_mul_of_nonneg_left h (by positivity)

theorem subfieldSubmoduleDep_2 {n : ℕ} (k : ℕ) (hn : 0 < n) (J : ℝ) (z : ι → ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (τ : ι → ℝ) {q p : ℕ} [Fact p.Prime] (hpq : ¬ (p : ℤ) ∣ q)
    (E : ℕ) {P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n)}
    (hP : mvPolynomialInProof_50 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) n k τ P ∈
      submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) (lexInProof (s := s) n k τ) E)
    {z' : ExplicitBoundsCarrier_3 ι φ s → ℤ}
    (hz' : ZMODCondition q ((p : ℤ) ^ n) (inlInr_43 n k q J z u) (inlLog n k q J τ z u) z')
    (h0 : ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z')
      (supportMonomial_18 (s := s) p (ResidueGeometry.PrimeFieldClosure p) n k hn τ E (mvPolynomialInProof_50 (s := s) p
        (ResidueGeometry.PrimeFieldClosure p) n k τ P)) = 0) :
    ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) P = 0 := by
  set K := ResidueGeometry.PrimeFieldClosure p
  set I := logInProof_61 n k q J
  have ht : (q : ℤ) ^ I * z' inrInl_7 ≡ 1 [ZMOD (p : ℤ) ^ n] := hz' inrInl_7
  set c : K := (z' inrInl_7 : K)
  have hc : c ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff K p]
    intro hpz
    have h1 : (p : ℤ) ∣ 1 := by
      simpa using dvd_add ((dvd_pow_self (p : ℤ) hn.ne').trans ht.dvd)
        (dvd_mul_of_dvd_right hpz ((q : ℤ) ^ I))
    exact (Fact.out : p.Prime).not_dvd_one (mod_cast h1)
  set x := wittVector_2 p K z'
  set x' := weierstrassCurveToAffine_3 n k τ c x
  have hx' : (x' inrInl_7).coeff 0 = 1 := by
    have hx0 : (x inrInl_7).coeff 0 = c :=
      map_intCast (WittVector.constantCoeff (p := p) (R := K)) (z' inrInl_7)
    rw [coeffEqInlInr, hx0]
    simp [inlInr_45, inrInl_7, hc]
  have hF0 : ev K _ x' (mvPolynomialInProof_50 (s := s) (φ := φ) p K n k τ P) = 0 := by
    rw [← supportMonomialIdentity_32 hn k τ (p ^ (n - 1) * E) x' hx',
      supportMonomialIdentity_35 hn k τ _ c x (mvPolynomialInProof_50 p K n k τ P) fun a ha =>
        prodLePow_15 hn k τ E a ((Finsupp.mem_supported K _).mp hP ha)]
    exact mul_eq_zero_of_right _ h0
  rw [mvPolynomialInProof_50, depIdentity_18, coeffTruncatedWittVectorGt (w := wittVector_2 p K z) ?_ P] at hF0
  · exact hF0
  intro l
  obtain ⟨b, hb1, hb2⟩ := wittVectorGtInl k τ x' hx' l
  have hmodImpl : z' (Sum.inl l) ≡ z l * z' inrInl_7 ^ explicitBounds_20 n k τ l [ZMOD (p : ℤ) ^ n] := by
    have h1 : (q : ℤ) ^ (I * explicitBounds_20 n k τ l) * z' (Sum.inl l) ≡ z l [ZMOD (p : ℤ) ^ n] :=
      hz' (Sum.inl l)
    calc z' (Sum.inl l) = z' (Sum.inl l) * 1 ^ explicitBounds_20 n k τ l := by ring
      _ ≡ z' (Sum.inl l) * ((q : ℤ) ^ I * z' inrInl_7) ^ explicitBounds_20 n k   τ l [ZMOD _] :=
        ((ht.pow _).mul_left _).symm
      _ = (q : ℤ) ^ (I * explicitBounds_20 n k τ l) * z' (Sum.inl l) *
          z' inrInl_7 ^ explicitBounds_20 n k τ l := by ring
      _ ≡ z l * z' inrInl_7 ^ explicitBounds_20 n k τ l [ZMOD _] := h1.mul_right _
  have hxl : WittVector.truncate n (x' (Sum.inl l)) =
      WittVector.truncate n (z l : WittVector p K) *
        WittVector.truncate n (x' inrInl_7) ^ explicitBounds_20 n k τ l := by
    change WittVector.truncate n (WittVector.teichmuller p (c⁻¹ ^ explicitBounds_20 n k τ l) *
        (z' (Sum.inl l) : WittVector p K)) = WittVector.truncate n (z l : WittVector p K) *
      WittVector.truncate n (WittVector.teichmuller p (c⁻¹ ^ 1) *
        (z' inrInl_7 : WittVector p K)) ^ explicitBounds_20 n k τ l
    rw [map_mul, map_mul, wittVectorIdentity_37 n hmodImpl, Int.cast_mul, Int.cast_pow, map_mul,
      pow_one]
    simp only [map_pow]
    ring
  change WittVector.truncate n (WittVector.map _ (_ * _)) = _
  rw [hb1, hxl, mul_assoc, hb2, mul_one]
  rfl

end ExplicitBounds.IntegerPointReduction
