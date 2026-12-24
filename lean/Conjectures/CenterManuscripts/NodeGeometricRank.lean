import Mathlib

/-!
Rank of any prime affine algebra with finitely many geometric points.
The Nullstellensatz gives a separating family of evaluations. In a domain
one member of a finite separating family must already be injective.
-/
namespace GeometricRank
open MvPolynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem faithful {D ι : Type} [CommRing D] [IsDomain D] [Algebra F D] [Finite ι]
    (φ : ι → D →ₐ[F] K) (sep : ∀ z : D, (∀ i, φ i z = 0) → z = 0) :
    ∃ i, Function.Injective (φ i) := by
  classical
  let := Fintype.ofFinite ι
  by_contra! bad
  have w (i : ι) : ∃ z, φ i z = 0 ∧ z ≠ 0 := by
    by_contra! h
    exact bad i ((injective_iff_map_eq_zero _).mpr h)
  choose z hz hn using w
  have nh : (∏ i, z i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hn i
  apply nh
  refine sep _ fun i => ?_
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hz i)

variable {σ : Type} (J : Ideal (MvPolynomial σ F)) (K)

noncomputable def atPoint (x : zeroLocus K J) : (MvPolynomial σ F ⧸ J) →ₐ[F] K :=
  Ideal.Quotient.liftₐ J (aeval x.val) (mem_zeroLocus_iff.mp x.property)

theorem bij : Function.Bijective (atPoint K J) := by
  let π := Ideal.Quotient.mkₐ F J
  constructor
  · intro x y e
    apply Subtype.ext
    funext i
    have he := DFunLike.congr_fun e (π (X i))
    change aeval x.val (X i : MvPolynomial σ F) = aeval y.val (X i : MvPolynomial σ F) at he
    simpa only [aeval_X] using he
  · intro φ
    let x := (φ.comp π) ∘ X
    have e : aeval x = φ.comp π := (aeval_unique _).symm
    have hx : x ∈ zeroLocus K J := by
      refine mem_zeroLocus_iff.mpr fun f hf => ?_
      rw [e,AlgHom.comp_apply,show π f = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hf,map_zero]
    refine ⟨⟨x,hx⟩,?_⟩
    apply DFunLike.ext
    intro z
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective F J z
    exact DFunLike.congr_fun e f

theorem finite [Finite σ] [IsAlgClosed K] [Algebra.IsAlgebraic F K]
    [J.IsPrime] (hf : (zeroLocus K J).Finite) :
    FiniteDimensional F (MvPolynomial σ F ⧸ J) := by
  let := hf.fintype
  have sep (z : MvPolynomial σ F ⧸ J) (h : ∀ x, atPoint K J x z = 0) : z = 0 := by
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective z
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hv : f ∈ vanishingIdeal F (zeroLocus K J) :=
      mem_vanishingIdeal_iff.mpr fun x hx => h ⟨x,hx⟩
    rwa [IsPrime.vanishingIdeal_zeroLocus] at hv
  obtain ⟨x,hx⟩ := faithful (atPoint K J) sep
  have : Algebra.IsIntegral F (MvPolynomial σ F ⧸ J) :=
    Algebra.isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.of_injective _ hx)
  exact Algebra.IsIntegral.finite

theorem rank [CharZero F] [Finite σ] [IsAlgClosed K] [Algebra.IsAlgebraic F K]
    [J.IsPrime] (hf : (zeroLocus K J).Finite) :
    FiniteDimensional F (MvPolynomial σ F ⧸ J) ∧
    Module.finrank F (MvPolynomial σ F ⧸ J) = (zeroLocus K J).ncard := by
  let D := MvPolynomial σ F ⧸ J
  have fd := finite K J hf
  refine ⟨fd,?_⟩
  have fld : IsField D := isField_of_isIntegral_of_isField' (Field.toIsField F)
  have card : Nat.card (D →ₐ[F] K) = Module.finrank F D := by
    let _ : Field D := fld.toField
    rw [Nat.card_eq_fintype_card]
    exact AlgHom.card F D K
  rw [← card, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.ofBijective _ (bij K J))).symm

end GeometricRank

open MvPolynomial

theorem Conjectures.CenterManuscripts.NodeGeometricRank : (by
  classical
  exact ∀ m : ℕ, let R := MvPolynomial (Fin m) ℚ; let F := FractionRing R; ∀ T : Finset (MvPolynomial (Fin 2) R), let J := Ideal.span ((MvPolynomial.map (algebraMap R F)) '' (↑T : Set (MvPolynomial (Fin 2) R))); let D := MvPolynomial (Fin 2) F ⧸ J; let L := AlgebraicClosure F; let W := {u : L × L | ∀ f ∈ T, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.map (algebraMap R F) f) = 0}; J.IsPrime → W.Finite → W.Nonempty → IsDomain D ∧ FiniteDimensional F D ∧ Module.finrank F D = W.ncard) := by
  classical
  intro m R F T J D L W hj hf _
  let pair := fun u : L × L => ![u.1,u.2]
  have inj : Function.Injective pair := by
    intro u v e
    exact Prod.ext (congrFun e 0) (congrFun e 1)
  have im : pair '' W = zeroLocus L J := by
    unfold J
    rw [zeroLocus_span]
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩ f ⟨g,hg,rfl⟩
      exact hu g hg
    · intro hx
      have e : pair (x 0,x 1) = x := by funext i; fin_cases i <;> rfl
      refine ⟨(x 0,x 1),?_,e⟩
      intro f hf
      change aeval (pair (x 0,x 1)) _ = 0
      rw [e]
      exact hx _ ⟨f,hf,rfl⟩
  obtain ⟨fd,h⟩ := GeometricRank.rank L J (im ▸ hf.image pair)
  exact ⟨inferInstance,fd,h.trans (im ▸ Set.ncard_image_of_injective W inj)⟩
