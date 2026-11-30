import Lib.GroupScheme.Raynaud.IntegralComponents
import Lib.GroupScheme.Raynaud.CotangentExponent
import Lib.GroupScheme.Raynaud.TorsionReadings

/-! # Raynaud's equations over the original valuation ring

A lift of the residue embedding sends a generator of the finite field's units
to a primitive root in the coefficient ring. Together with the integral bases
of the actual character components this supplies the input of Raynaud 1.4.1.
-/

noncomputable section

namespace New.Raynaud

open IsLocalRing Module MvPolynomial Fin.NatCast
open scoped Classical

variable {F R A : Type*} [Field F] [Fintype F] [CommRing R] [IsDomain R] [IsLocalRing R]
  [CommRing A] [Bialgebra R A]

/-- The explicit equations and coordinate algebra of a Raynaud kernel. The
coordinates generate the fundamental components, and all the digit monomials
give their prescribed characters. The linearized equations identify the
cotangent classes of the same generators with the coordinate residue classes. -/
def HasIntegralPresentation (V : _root_.Raynaud.VectorSpaceAction F R A) (p : ℕ)
    (ι : F →+* ResidueField R) : Prop :=
  ∃ (r : ℕ+) (χ : MulChar F R) (x : Fin r → A) (δ : Fin r → R),
    Fintype.card F = p ^ (r : ℕ) ∧ (∀ a, residue R (χ a) = ι a) ∧
    (∀ i : Fin r, V.component (χ ^ p ^ (i : ℕ)) = R ∙ x i) ∧
    (∀ i, x i ^ p = δ i • x (i + 1)) ∧
    (∀ i, δ i ∣ (p : R)) ∧
    (∀ (K : Type) [NormedField K] [Algebra R K] (f : A →ₐ[R] K),
      f ≠ (Algebra.ofId R K).comp (Bialgebra.counitAlgHom R A) → ∀ i : Fin r,
        f (x i) ≠ 0 ∧
        -Real.logb p ‖f (x i)‖ =
          (∑ k ∈ Finset.range r, (p : ℝ) ^ (r - 1 - k : ℕ) *
            (-Real.logb p ‖algebraMap R K (δ (i + (k : Fin r)))‖)) / ((p : ℝ) ^ (r : ℕ) - 1) ∧
        ((∀ t : R, ‖algebraMap R K t‖ ≤ 1) → ‖(p : K)‖ = (p : ℝ)⁻¹ →
          -Real.logb p ‖f (x i)‖ ∈ Set.Icc (0 : ℝ) (1 / (p - 1 : ℝ)))) ∧
    (∀ [Fact p.Prime] [Algebra R ℂ_[p]], ∃ b : Fin r → ℚ,
      (∀ i, -Real.logb p ‖algebraMap R ℂ_[p] (δ i)‖ = b (i + 1)) ∧
      ∀ f : A →ₐ[R] ℂ_[p], f ≠ (Algebra.ofId R ℂ_[p]).comp (Bialgebra.counitAlgHom R A) →
        ∀ i : Fin r, -Real.logb p ‖f (x i)‖ = CarryWeight.radius p r (fun j ↦ b (j : Fin r)) i.val) ∧
    (∀ a : Fin r → ℕ, (∀ i, a i ≤ p - 1) → (∃ i, a i ≠ 0) →
      V.component (χ ^ _root_.Raynaud.N p a) = R ∙ ∏ i, x i ^ a i) ∧
    LinearIndependent R (fun a : Fin r → Fin p ↦ ∏ i, x i ^ (a i : ℕ)) ∧
    Submodule.span R (Set.range fun a : Fin r → Fin p ↦ ∏ i, x i ^ (a i : ℕ)) = ⊤ ∧
    (∃ φ : (MvPolynomial (Fin r) R ⧸ Ideal.span (Set.range fun i : Fin r ↦
        (X i ^ p - C (δ i) * X (i + 1) : MvPolynomial (Fin r) R))) ≃ₐ[R] A,
      ∀ i, φ (Ideal.Quotient.mk _ (X i)) = x i) ∧
    let J := _root_.Raynaud.augmentationIdeal R A
    J = Ideal.span (Set.range x) ∧
    ∃ e : J.Cotangent ≃ₗ[R] (Π i : Fin r, R ⧸ Ideal.span {δ (i - 1)}),
      ∀ (c : Fin r → R) (h : ∑ i, c i • x i ∈ J),
        e (J.toCotangent ⟨∑ i, c i • x i, h⟩) =
          fun i ↦ Ideal.Quotient.mk (Ideal.span {δ (i - 1)}) (c i)

omit [IsDomain R] in
/-- A fundamental character has a primitive value of full tame order already
in the coefficient ring. -/
theorem exists_primitive_of_fundamental (χ : MulChar F R) (ι : F →+* ResidueField R)
    (hχ : ∀ x, residue R (χ x) = ι x) : ∃ ζ : R, IsPrimitiveRoot ζ (Fintype.card F - 1) := by
  obtain ⟨u, hu⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := Fˣ)).mp inferInstance
  let f := χ.toMonoidHom.comp (Units.coeHom F)
  have inj : Function.Injective f := fun x y eq ↦ Units.ext (ι.injective (by
    rw [← hχ, ← hχ]; exact congrArg (residue R) eq))
  refine ⟨f u, IsPrimitiveRoot.iff_orderOf.mpr ?_⟩
  rw [orderOf_injective f inj, hu, Nat.card_eq_fintype_card, Fintype.card_units]

/-- The full local presentation from the descended bases and the coefficient
character, with the Fourier constants supplied by the source theorem. -/
theorem presentation_of_character_bases (V : _root_.Raynaud.VectorSpaceAction F R A)
    {p : ℕ} [Fact p.Prime] [CharP F p] (ι : F →+* ResidueField R)
    (χ : MulChar F R) (hχ : ∀ x, residue R (χ x) = ι x)
    (bases : ∀ ψ : MulChar F R, Nonempty (Basis Unit R (V.component ψ))) :
    HasIntegralPresentation V p ι := by
  let := Fintype.ofFinite (MulChar F R)
  obtain ⟨r, -, hc⟩ := FiniteField.card F p
  obtain ⟨ζ, hζ⟩ := exists_primitive_of_fundamental χ ι hχ
  have hq : IsUnit ((Fintype.card F : R) - 1) := by
    rw [← _root_.Raynaud.card_units_cast]
    exact isUnit_card_units_of_embedding ι
  have free (ψ : MulChar F R) : ∃ v : A, V.component ψ = R ∙ v ∧ ∀ c : R, c • v = 0 → c = 0 := by
    obtain ⟨b⟩ := bases ψ
    refine ⟨(b ()).val, ?_, fun c hc ↦ ?_⟩
    · have eq := congrArg (Submodule.map (V.component ψ).subtype) b.span_eq
      simpa [Submodule.map_span, Set.range_unique] using eq.symm
    · have hz : c • b () = 0 := Subtype.ext hc
      simpa using congrArg (b.coord ()) hz
  obtain ⟨x, δ, gen, powers, digit, li, spans, φ, coords, bij⟩ :=
    V.exists_presentation_of_fundamental hc hq hζ (maximalIdeal.isMaximal R).ne_top
      (fun a ha ↦ by simpa using notMem_maximalIdeal.mp ha) ι hχ free
  have hJ := V.augmentationIdeal_eq_span hq x gen spans
  have dvd := relation_dvd_characteristic V hJ powers li spans
  refine ⟨r, χ, x, δ, hc, hχ, gen, powers, dvd, ?_, ?_, digit, li, spans,
    ⟨AlgEquiv.ofBijective φ bij, coords⟩, hJ, ?_⟩
  · intro K _ _ f hf i
    obtain ⟨hn, hv⟩ := torsion_coordinate_valuation powers hJ f hf i
    exact ⟨hn, hv, fun hR hp ↦ torsion_coordinate_bounds powers hJ dvd hR hp f hf i⟩
  · intro _ _
    exact exists_padic_torsion_radii powers hJ
  rw [hJ]
  have hp := (Fact.out : p.Prime).two_le
  exact ⟨_root_.Raynaud.cotangentEquiv x hp powers li spans,
    _root_.Raynaud.cotangentEquiv_apply x hp powers li spans⟩

end New.Raynaud
