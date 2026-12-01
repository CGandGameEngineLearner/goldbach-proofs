import New.Congruences.BrumerStark.HilbertCuspidalTrace
import New.Congruences.BrumerStark.HilbertInertiaPolynomial
import New.Congruences.BrumerStark.WilesChartQuotient

/-! # The ordinary quotient on the independently attached classical representation

Include the classical point in the trace interpolation, but omit it when testing
ordinarity. Its own chart denominator is nonzero. The change of basis at that point
therefore identifies the interpolated representation with the actual classical one.
-/

open New NumberField Matrix Polynomial

namespace ERH.DKRibet

/-- The quotient character propagates to the specified representation at `none`.
The local flag is required only at the auxiliary points indexed by `some`. -/
theorem exists_ordinary_quotient_at_classical_hilbert_point
    {F R ι : Type} [Field F] [NumberField F] [Algebra F Ω]
    [CommRing R] [TopologicalSpace R] [CompactSpace R] {p : ℕ} [Fact p.Prime]
    (point : Option ι → R →+* PadicAlgCl p) (hpoint : ∀ i, Continuous (point i))
    (hsep : Function.Injective fun x : R ↦ fun i : ι ↦ point (some i) x)
    (r : Option ι → Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p)) (hr : ∀ i, Continuous (r i))
    (c : Gal(Ω/F)) (hc : c*c = 1) (hodd : ∀ i : ι, (r (some i) c).val.det = -1)
    (bad : Option ι → Finset (FinPlace F)) (a b : FinPlace F → R)
    (hgood : ∀ i v, v ∉ bad i → ∀ A : ClosurePlace, IsPlaceOver A v →
      (∀ g ∈ inertiaGroup Gal(Ω/F) A, r i g = 1) ∧ ∀ g : Gal(Ω/F), IsFrob A v.q g →
        (r i g).val.charpoly = X ^ 2 - C (point i (a v)) * X + C (point i (b v)))
    (hirr : ∀ V : Submodule (PadicAlgCl p) (Fin 2 → PadicAlgCl p),
      (∀ g x, x ∈ V → (r none g).val *ᵥ x ∈ V) → V = ⊥ ∨ V = ⊤)
    (D : Subgroup Gal(Ω/F)) (δ : D → R)
    (hsource : ∀ i : ι, HasQuotientCharacter (fun g : D ↦ (r (some i) g).val)
      (fun g ↦ point (some i) (δ g))) :
    ∃ (η : D →* (PadicAlgCl p)ˣ) (M : GL (Fin 2) (PadicAlgCl p)), Continuous η ∧
      (∀ g, (η g : PadicAlgCl p) = point none (δ g)) ∧ ∀ g : D,
      (M⁻¹ * r none g * M).val 1 0 = 0 ∧ (M⁻¹ * r none g * M).val 1 1 = η g := by
  have sep : Function.Injective fun x : R ↦ fun i ↦ point i x :=
    fun _ _ e ↦ hsep (funext fun i ↦ congrFun e (some i))
  obtain ⟨T, -, hT, -⟩ := exists_continuous_frobenius_interpolant point hpoint sep
    (fun i g ↦ (r i g).val.trace) (fun i ↦ (Units.continuous_val.comp (hr i)).matrix_trace) bad a (by
      intro i v hv A hA g hg
      have e := congrArg (fun f : (PadicAlgCl p)[X] ↦ f.coeff 1) ((hgood i v hv A hA).2 g hg)
      simpa [Matrix.charpoly_fin_two, Polynomial.coeff_sub, Polynomial.coeff_X_pow] using e.symm)
  have det (i : Option ι) : (r i c).val.det = -1 := by
    cases i with
    | some i => exact hodd i
    | none =>
      exact odd_at_weight_of_separating_traces (fun i ↦ point (some i)) hsep
        (fun i ↦ r (some i) c) (fun i ↦ by rw [← map_mul, hc, map_one]) hodd
        (T c) (fun i ↦ hT (some i) c) (point none) (r none c)
        (by rw [← map_mul, hc, map_one]) (hT none c)
  obtain ⟨ρ, -, -, readTrace, chart, -⟩ := exists_rep_at_weight_of_frobenius_polynomials
    point hpoint sep r hr c hc det bad a b hgood (point none) (hpoint none)
  obtain ⟨s, hne⟩ := exists_commutator_trace_ne_two_of_odd_irreducible (r none) hirr c hc (det none)
  have trace (g : Gal(Ω/F)) := (readTrace g (T g) (fun i ↦ hT i g)).trans (hT none g)
  have irred := irreducible_of_commutator_trace_ne_two ρ (g := c) (h := s) (by rwa [trace])
  obtain ⟨z, N, hz, hs, ht⟩ := chart.resolve_left (not_upper_of_irreducible ρ irred)
  obtain ⟨P, hP⟩ := (hs none).resolve_left (fun h ↦ hz h.1)
  have basis (g : Gal(Ω/F)) : ρ g = P⁻¹ * r none g * P := by
    apply Units.ext
    rw [ht, hP, smul_smul, inv_mul_cancel₀ hz, one_smul]
  have aux : HasWilesWeightChart (fun i : ι ↦ liftWeightPoint (point (some i)))
      (fun i ↦ r (some i)) (liftWeightPoint (point none)) ρ :=
    ⟨z, N, hz, fun i ↦ hs (some i), ht⟩
  have sep' := lift_weight_points (fun i : ι ↦ point (some i)) hsep
  obtain ⟨M, hM⟩ := aux.exists_triangular (fun x hx ↦ sep' (funext fun i ↦ (hx i).trans (map_zero _).symm))
    D (fun g ↦ algebraMap R (Localization.Away (2 : R)) (δ g)) (by simpa only [liftWeightPoint_algebraMap] using hsource)
  let B := P*M
  have hB (g : D) : (B⁻¹ * r none g * B).val 1 0 = 0 ∧
      (B⁻¹ * r none g * B).val 1 1 = point none (δ g) := by
    simpa only [B, basis, _root_.mul_inv_rev, mul_assoc, liftWeightPoint_algebraMap] using hM g
  -- Read the quotient from the actual representation, as in erh-3's OrdinaryChartConsumer.
  let σ : D →* GL (Fin 2) (PadicAlgCl p) := ((MulAut.conj B⁻¹).toMonoidHom.comp (r none)).comp D.subtype
  have hσ (g : D) : σ g = B⁻¹ * r none g * B := by simp [σ]
  have lower (g : D) : (σ g).val 1 0 = 0 := (hσ g).symm ▸ (hB g).1
  let f : D →* PadicAlgCl p :=
    { toFun := fun g ↦ (σ g).val 1 1
      map_one' := by simp
      map_mul' := fun g h ↦ by simp [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, lower] }
  have contRep : Continuous σ := by
    change Continuous fun g : D ↦ B⁻¹ * r none g.val * B⁻¹⁻¹
    exact (((hr none).comp continuous_subtype_val).const_mul _).mul_const _
  have contF : Continuous f := (Units.continuous_val.comp contRep).matrix_elem 1 1
  refine ⟨f.toHomUnits, B, Units.continuous_iff.mpr ⟨contF, contF.comp continuous_inv⟩, ?_, ?_⟩
  · intro g
    change (σ g).val 1 1 = _
    rw [hσ]
    exact (hB g).2
  · intro g
    exact ⟨(hB g).1, congrArg (fun A : GL (Fin 2) (PadicAlgCl p) ↦ A.val 1 1) (hσ g).symm⟩

/-- An ordinary unit Hecke eigenvalue in the compact coefficient algebra determines
simultaneous values of all the auxiliary unramified characters on the decomposition group.
Powers of an arithmetic Frobenius times inertia are dense, and the image of the weight
algebra in the product of the coefficient fields is closed. -/
theorem exists_common_ordinary_reading
    {F R ι : Type} [Field F] [NumberField F] [Algebra F Ω]
    [CommRing R] [TopologicalSpace R] [CompactSpace R] {p : ℕ} [Fact p.Prime]
    (point : ι → R →+* PadicAlgCl p) (hpoint : ∀ i, Continuous (point i))
    {v : FinPlace F} {A : ClosurePlace} (hA : IsPlaceOver A v) (u : R)
    (η : ι → decompGroup Gal(Ω/F) A →* (PadicAlgCl p)ˣ) (hη : ∀ i, Continuous (η i))
    (inert : ∀ i g, g.val ∈ inertiaGroup Gal(Ω/F) A → η i g = 1)
    (frob : ∀ i g, IsFrob A v.q g.val → (η i g : PadicAlgCl p) = point i u) :
    ∃ δ : decompGroup Gal(Ω/F) A → R, ∀ g i, point i (δ g) = η i g := by
  let D := decompGroup Gal(Ω/F) A
  let eval (t : R) (i : ι) := point i t
  let val (g : D) (i : ι) := (η i g : PadicAlgCl p)
  have closed : IsClosed {g : D | val g ∈ Set.range eval} :=
    (isCompact_range (continuous_pi hpoint)).isClosed.preimage
      (continuous_pi fun i ↦ Units.continuous_val.comp (hη i))
  obtain ⟨s, hs⟩ := hA.exists_isFrob Gal(Ω/F)
  let φ : D := ⟨s, hs.left⟩
  have hφ : IsFrob A (residueCard (fixedFieldOf D) A) φ := by
    rw [hA.residueCard_fixedFieldOf_decompGroup Gal(Ω/F)]
    exact hs
  obtain ⟨-, gen, -⟩ := (hA.isLocalGalois_decompGroup Gal(Ω/F)).frobenius_spec
  have mem (g : D) : val g ∈ Set.range eval := by
    refine isClosed_property (gen hφ) closed (fun t ↦ ?_) g
    refine ⟨u ^ t.1, funext fun i ↦ ?_⟩
    change point i (u ^ t.1) = (η i (φ ^ t.1 * t.2.val) : PadicAlgCl p)
    rw [map_pow, map_mul, map_pow, inert i _ t.2.property, mul_one, Units.val_pow_eq_pow_val, frob i φ hs]
  choose δ hδ using mem
  exact ⟨δ, fun g i ↦ congrFun (hδ g) i⟩

/-- All fields of the DK representation at an irreducible classical point. At each prime above `p`, the auxiliary
ordinary characters and their unit eigenvalue in the weight algebra determine the local
character at the specified point, including its value at every arithmetic Frobenius. -/
theorem ordinary_hilbert_representation_at_irreducible_point
    {F R ι : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    [CommRing R] [TopologicalSpace R] [CompactSpace R] {p : ℕ} [Fact p.Prime]
    {k : ℕ}
    (point : Option ι → R →+* PadicAlgCl p) (hpoint : ∀ i, Continuous (point i))
    (hsep : Function.Injective fun x : R ↦ fun i : ι ↦ point (some i) x)
    (r : Option ι → Gal(New.Ω/F) →* GL (Fin 2) (PadicAlgCl p)) (hr : ∀ i, Continuous (r i))
    (irr : ∀ V : Submodule (PadicAlgCl p) (Fin 2 → PadicAlgCl p),
      (∀ g x, x ∈ V → (r none g).val *ᵥ x ∈ V) → V = ⊥ ∨ V = ⊤)
    (c : Gal(New.Ω/F)) (hc : c*c = 1) (hodd : ∀ i : ι, (r (some i) c).val.det = -1)
    (bad : Option ι → Finset (FinPlace F)) (a b : FinPlace F → R)
    (hgood : ∀ i v, v ∉ bad i → ∀ A : ClosurePlace, New.IsPlaceOver A v →
      (∀ g ∈ inertiaGroup Gal(New.Ω/F) A, r i g = 1) ∧ ∀ g : Gal(New.Ω/F), New.IsFrob A v.q g →
        (r i g).val.charpoly = X ^ 2 - C (point i (a v)) * X + C (point i (b v)))
    (ψ : Gal(New.Ω/F) →* (PadicAlgCl p)ˣ)
    (hdet : ∀ g, (r none g).val.det =
      ((ψ g * cyclotomicCharIn (PadicAlgCl p) New.Ω p g ^ (k-1) : (PadicAlgCl p)ˣ) : PadicAlgCl p))
    (hlocal : ∀ v : FinPlace F, p ∣ v.q → ∀ A : ClosurePlace, New.IsPlaceOver A v → ∀ i : ι,
      ∃ (η : decompGroup Gal(New.Ω/F) A →* (PadicAlgCl p)ˣ) (M : GL (Fin 2) (PadicAlgCl p)),
        Continuous η ∧ (∀ g, g.val ∈ inertiaGroup Gal(New.Ω/F) A → η g = 1) ∧
        (∀ g, New.IsFrob A v.q g.val → (η g : PadicAlgCl p) = point (some i) (a v)) ∧
        ∀ g : decompGroup Gal(New.Ω/F) A, (M⁻¹ * r (some i) g * M).val 1 0 = 0 ∧
          (M⁻¹ * r (some i) g * M).val 1 1 = η g) :
    IsOrdinaryHilbertRepresentation F p k (bad none) ψ (fun v ↦ point none (a v)) (r none) := by
  refine ⟨hr none, exists_finite_coefficient_field (hr none), irr, hdet, ?_, ?_⟩
  · intro v hv _ A hA
    refine ⟨(hgood none v hv A hA).1, fun g hg ↦ ?_⟩
    have eqn := congrArg (fun f : (PadicAlgCl p)[X] ↦ f.coeff 1) ((hgood none v hv A hA).2 g hg)
    simpa [Matrix.charpoly_fin_two, Polynomial.coeff_sub, Polynomial.coeff_X_pow] using eqn
  · intro v hv A hA
    choose η₀ M₀ cont₀ inert₀ frob₀ basis₀ using hlocal v hv A hA
    obtain ⟨δ, hδ⟩ := exists_common_ordinary_reading (fun i ↦ point (some i)) (fun i ↦ hpoint (some i))
      hA (a v) η₀ cont₀ inert₀ frob₀
    let D := decompGroup Gal(Ω/F) A
    have source (i : ι) : HasQuotientCharacter (fun g : D ↦ (r (some i) g).val)
        (fun g ↦ point (some i) (δ g)) := by
      apply (hasQuotientCharacter_iff_exists_triangular ((r (some i)).comp D.subtype) _).mpr
      exact ⟨M₀ i, fun g ↦ ⟨(basis₀ i g).1, (basis₀ i g).2.trans (hδ g i).symm⟩⟩
    obtain ⟨η, M, cont, value, basis⟩ := exists_ordinary_quotient_at_classical_hilbert_point
      point hpoint hsep r hr c hc hodd bad a b hgood irr (decompGroup Gal(New.Ω/F) A) δ source
    refine ⟨η, M, cont, fun g hg ↦ Units.ext ?_, fun g hg ↦ ?_, fun g ↦ ?_⟩
    · have h : δ g = 1 := hsep (funext fun i ↦ (hδ g i).trans
        ((congrArg Units.val (inert₀ i g hg)).trans (map_one (point (some i))).symm))
      simpa only [h, map_one, Units.val_one] using value g
    · exact (value g).trans (congrArg (point none) (hsep (funext fun i ↦ (hδ g i).trans (frob₀ i g hg))))
    · have h := (diagonal_and_charpoly_of_quotient M (r none g.val) (η g) (basis g).1 (basis g).2).1
      exact ⟨(basis g).1, by simpa only [hdet, MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_div_eq_div_val] using h, (basis g).2⟩

end ERH.DKRibet
