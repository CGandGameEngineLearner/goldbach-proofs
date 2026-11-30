import New.Derivatives.Vacuum.CubicalFibreUniformisationLinear
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.LinearAlgebra.Countable

/-!
# Uniformisation by the specified physical exponential

A surjective additive map to a complex abelian variety, holomorphic at zero with discrete
kernel, agrees with its Lie exponential after a complex linear change of coordinates.
The resulting uniformisation keeps the given map, so its signed line and chart readings
can be used on precisely the same coordinates.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory NumberField New New.Space

namespace New.Uniformisation

variable {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A]
  {V W : Type} [FinComplexSpace V] [FinComplexSpace W]

/-- On a proper smooth commutative group over the complex numbers, a surjection
from a complex vector space supplies the scheme-theoretic surjectivity of multiplication. -/
theorem surjective_nsmul_of_exponential [IsProper A.hom]
    (e : V →+ (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ A)) (hs : Function.Surjective e)
    (m : ℕ) (hm : m ≠ 0) : Surjective (m • 𝟙 A).left := by
  let f := (m • 𝟙 A).left
  have : IsProper (f ≫ A.hom) := by
    rw [show f ≫ A.hom = A.hom from Over.w _]
    infer_instance
  have : IsProper f := .of_comp f A.hom
  have h_closed := (f.isClosedMap _ isClosed_univ)
  rw [Set.image_univ] at h_closed
  refine ⟨fun x ↦ ?_⟩
  by_contra hx
  obtain ⟨y, hy⟩ := exists_point_mem A h_closed.isOpen_compl.isLocallyClosed
    (show (Set.range f)ᶜ.Nonempty from ⟨x, hx⟩)
  obtain ⟨z, hz⟩ := hs y
  let w := (m : ℂ)⁻¹ • z
  have hw : m • w = z := by simp [w, ← Nat.cast_smul_eq_nsmul ℂ m, hm]
  have h_point : e w ≫ (m • 𝟙 A) = y := by rw [comp_nsmul, Category.comp_id, ← map_nsmul, hw, hz]
  exact hy ⟨(e w).left _, congrArg (fun t : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ A ↦
    t.left (default : Spec (CommRingCat.of ℂ))) h_point⟩

/-- The lift of a surjective holomorphic exponential with discrete kernel to any
uniformising space is a complex linear equivalence. -/
theorem exists_linearEquiv_of_exponential (u : Uniformisation A W)
    (e : V →+ (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ A))
    (he : HolomorphicAt (atGeneric e) 0) (hs : Function.Surjective e)
    (L : Submodule ℤ V) [DiscreteTopology L] (hk : ∀ z, e z = 0 ↔ z ∈ L) :
    ∃ T : V ≃L[ℂ] W, ∀ z, u.expMap (T z) = e z := by
  obtain ⟨F, hF⟩ := u.universal e he
  have h_inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).2
    intro v hv
    have h_line (a : ℂ) : a • v ∈ L := by
      rw [← hk, ← hF, map_smul, hv, smul_zero, map_zero]
    have h_cont : Continuous (fun a : ℂ ↦ a • v) := continuous_id.smul continuous_const
    have h := TotallyDisconnectedSpace.eq_of_continuous _ (h_cont.subtype_mk h_line) 1 0
    simpa using congrArg Subtype.val h
  let R := LinearMap.range F.toLinearMap
  have h_onto : Function.Surjective (fun l : u.lattice ↦ R.mkQ (l : W)) := by
    intro q
    obtain ⟨w, rfl⟩ := R.mkQ_surjective q
    obtain ⟨v, hv⟩ := hs (u.expMap w)
    have h_period : w - F v ∈ u.lattice := by
      rw [u.eq_zero_iff, map_sub, hF, hv, sub_self]
    refine ⟨⟨w - F v, h_period⟩, ?_⟩
    have h_zero : R.mkQ (F v) = 0 := (Submodule.Quotient.mk_eq_zero R).2 ⟨v, rfl⟩
    change R.mkQ (w - F v) = R.mkQ w
    rw [map_sub, h_zero, sub_zero]
  have : Countable u.lattice := Countable.of_moduleFinite (R := ℤ)
  have : Countable (W ⧸ R) := h_onto.countable
  have h_surj : Function.Surjective F := by
    intro w
    by_contra hw
    have hn : R.mkQ w ≠ 0 := fun h ↦ hw ((Submodule.Quotient.mk_eq_zero R).1 h)
    have : Countable ℂ := (smul_left_injective ℂ hn).countable
    exact not_countable_complex (Set.countable_univ)
  exact ⟨(LinearEquiv.ofBijective F.toLinearMap ⟨h_inj, h_surj⟩).toContinuousLinearEquiv, hF⟩

/-- The uniformisation with the original exponential and prescribed kernel. -/
theorem exists_with_exponential (u : Uniformisation A W)
    (e : V →+ (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ A))
    (he : HolomorphicAt (atGeneric e) 0) (hs : Function.Surjective e)
    (L : Submodule ℤ V) [DiscreteTopology L] (hk : ∀ z, e z = 0 ↔ z ∈ L) :
    ∃ u' : Uniformisation A V, u'.expMap = e ∧ u'.lattice = L := by
  obtain ⟨T, hT⟩ := u.exists_linearEquiv_of_exponential e he hs L hk
  exact ⟨u.ofLinearEquiv T, AddMonoidHom.ext hT, Submodule.ext fun z ↦ by
    rw [mem_lattice_ofLinearEquiv, u.eq_zero_iff, hT, hk]⟩

end New.Uniformisation

namespace ERH.VacuumDescent.CubicalFibreModel

variable {K : Type} [Field K] {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
  {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : Parameters k} {n : ℕ}

/-- The actual half-ideal exponential on the marked projective fibre supplies both Lie
uniformisation fields. Its first-order behaviour and universal property follow from its kernel. -/
theorem hasCMUniformisation_of_physicalExponential {ι : Type} [Finite ι]
    {N : LineBundle ((Over.pullback (complexBase σ)).obj M.group).left ι} {d : ℕ}
    (hN : N.IsProjEmbedding ((Over.pullback (complexBase σ)).obj M.group).hom)
    (hd : SmoothOfRelativeDimension d ((Over.pullback (complexBase σ)).obj M.group).hom)
    (e : (InfinitePlace (P.E n) × Unit → ℂ) →+ (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (Over.pullback (complexBase σ)).obj M.group))
    (he : HolomorphicAt (atGeneric e) 0) (hs : Function.Surjective e)
    (hk : ∀ z, e z = 0 ↔ z ∈ realLattice (P.E n) Unit) :
    HasCMUniformisation σ M P n := by
  obtain ⟨u⟩ := hN.nonempty_uniformisation hd
  obtain ⟨u', _, hL⟩ := u.exists_with_exponential e he hs _ hk
  exact ⟨u', hL⟩

end ERH.VacuumDescent.CubicalFibreModel
