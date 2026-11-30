import Lib.Shimura.AbelianScheme.Pairings
import New.Derivatives.Field.HalfIdealBase
import New.Derivatives.Vacuum.CubicalFibreHalfIdeal

/-!
# The uniformising map of a cubical fibre model from a uniformisation of its complex fibre

Let `M` be a cubical fibre model over the integers of a field `K` and `σ : K →+* ℂ`. The signed
charts of `M` (`SignedCharts`) ask for an additive map `expMap` from `ℂ^(Φ × Unit)` to the points of
`M.group` over the complex base, holomorphic and vanishing on the period lattice. This file
constructs it from a uniformisation, in the sense of `New.Uniformisation`, of the complex fibre of
`M.group`: a base change `A'` of `M.group` along the complex base (`New.IsGroupBaseChange`).

## Main statements

* `complexPointEquiv`: the complex points of a base change `A'` of `M.group` are the points of
  `M.group` over the complex base, as additive groups.
* `exists_expMap_of_uniformisation`: a uniformisation `u` of `A'` by `V` gives an additive map
  from `V` onto the points of `M.group` over the complex base, holomorphic at every point, with
  kernel exactly the lattice of `u`.
* `HasCMUniformisation`: the one foundational input, for parameters `P` and a stage `n`: the
  complex fibre of `M.group` is uniformised by `ℂ^(Φ × Unit)` with period lattice the lattice
  `realLattice (P.E n) Unit` of the Weil dictionary, that is, the image of the inverse half-ideal
  under the CM type.
* `exists_expMap_holomorphic_period`: under `HasCMUniformisation`, the three fields `expMap`,
  `holomorphic`, `period` of the cubical vacuum input of `ERH.main_of_thetaModel_cubicalVacuum`,
  the period condition being stated on the inverse of `I_F 𝓞_E * J`.
* `cmExpMap`, `holomorphicAt_cmExpMap`, `cmExpMap_period`: the three fields as a definition and
  two theorems, for the other fields of the input to be stated along the same map;
  `cmExpMap_eq_zero_iff`, `surjective_cmExpMap`: the map is the uniformisation, not a degenerate
  map.

## Sources

That the complex fibre of the model is `ℂ^Φ / Φ(I⁻¹)` is the analytic description of abelian
varieties with complex multiplication (Shimura–Taniyama; Lang, *Complex Multiplication*, Chapter 1,
§4, and Chapter 3, §1, for the model over a number field; Serre–Tate, *Good reduction of abelian
varieties*, Theorem 6, for the abelian scheme over the integers after a finite extension).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory NumberField New New.Space

open scoped nonZeroDivisors

namespace ERH.VacuumDescent.CubicalFibreModel

variable {K : Type} [Field K] {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
  {A' : Over (Spec (CommRingCat.of ℂ))} [AddObj A'] [ModuleObj ℤ A']
  {p : (Over.map (complexBase σ)).obj A' ⟶ M.group}

variable (σ) in
/-- The complex base, as an object over the integers, is the image of the unit object over `ℂ`. -/
def complexBaseIso :
    Over.mk (complexBase σ) ≅
      (Over.map (complexBase σ)).obj (𝟙_ (Over (Spec (CommRingCat.of ℂ)))) :=
  Over.isoMk (Iso.refl _) (by simp)

/-- The complex points of a base change `A'` of the group of a cubical fibre model along the
complex base are the points of the group over the complex base, as additive groups. -/
def complexPointEquiv (h : IsGroupBaseChange (complexBase σ) p) :
    ComplexPoint A' ≃+ (Over.mk (complexBase σ) ⟶ M.group) where
  toFun x := (complexBaseIso σ).hom ≫ h.pointEquiv x
  invFun t := h.pointEquiv.symm ((complexBaseIso σ).inv ≫ t)
  left_inv x := by simp
  right_inv t := by simp
  map_add' x y := by simp [comp_add]

/-- The scheme morphism under the point of the model given by a complex point of the base change
is the complex point followed by the projection. -/
lemma complexPointEquiv_left (h : IsGroupBaseChange (complexBase σ) p) (x : ComplexPoint A') :
    (complexPointEquiv h x).left = x.left ≫ p.left := by
  simp [complexPointEquiv, complexBaseIso, IsGroupBaseChange.pointEquiv_apply]

/-- Transfer this specified uniformisation to the points of the integral model. -/
def markedExpMapOfBaseChange (h : IsGroupBaseChange (complexBase σ) p)
    {V : Type} [FinComplexSpace V] (u : Uniformisation A' V) :
    V →+ (Over.mk (complexBase σ) ⟶ M.group) :=
  (complexPointEquiv h).toAddMonoidHom.comp u.expMap

/-- Holomorphy, the exact period lattice and surjectivity hold on that same marked map. -/
theorem markedExpMapOfBaseChange_spec (h : IsGroupBaseChange (complexBase σ) p)
    {V : Type} [FinComplexSpace V] (u : Uniformisation A' V) :
    (∀ z, HolomorphicAt (fun w ↦ (markedExpMapOfBaseChange h u w).left) z) ∧
    (∀ z, markedExpMapOfBaseChange h u z = 0 ↔ z ∈ u.lattice) ∧
    Function.Surjective (markedExpMapOfBaseChange h u) := by
  unfold markedExpMapOfBaseChange
  refine ⟨fun z ↦ ?_, fun z ↦ ?_, (complexPointEquiv h).surjective.comp u.surjective⟩
  · have h_eq : (fun w ↦ (((complexPointEquiv h).toAddMonoidHom.comp u.expMap) w).left) =
        fun w ↦ atGeneric u.expMap w ≫ p.left := by
      funext w
      simp [complexPointEquiv_left]
    rw [h_eq]
    exact New.HasGermAt.comp_hom (u.holomorphicAt z) p.left
  · rw [u.eq_zero_iff]
    simp

/-- **The uniformising map of the model from a uniformisation of its complex fibre.** Let `A'` be
a base change of the group of a cubical fibre model along the complex base, and `u` a
uniformisation of `A'` by `V`. Then there is an additive map from `V` onto the points of the group
over the complex base which is holomorphic at every point and whose kernel is the lattice of
`u`. -/
theorem exists_expMap_of_uniformisation (h : IsGroupBaseChange (complexBase σ) p)
    {V : Type} [FinComplexSpace V] (u : Uniformisation A' V) :
    ∃ expMap : V →+ (Over.mk (complexBase σ) ⟶ M.group),
      (∀ z, HolomorphicAt (fun w ↦ (expMap w).left) z) ∧
      (∀ z, expMap z = 0 ↔ z ∈ u.lattice) ∧ Function.Surjective expMap :=
  ⟨markedExpMapOfBaseChange h u, markedExpMapOfBaseChange_spec h u⟩

/-- The marked map on the canonical complex fibre. -/
abbrev markedExpMap {V : Type} [FinComplexSpace V]
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj M.group) V) :=
  markedExpMapOfBaseChange (New.Variety.isGroupBaseChange_counit (complexBase σ) (A := M.group)) u

section Datum

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

variable (σ M) in
/-- **The complex uniformisation of the model with half-ideal periods (the foundational input).**
The complex fibre of the group of the model (its pull-back along the complex base) has a
uniformisation by `ℂ^(Φ × Unit)`, `Φ` the infinite places of `E = P.E n`, whose period lattice is
the lattice `realLattice E Unit` of the Weil dictionary: the image under the CM type of the
inverse half-ideal `I⁻¹`, `I = P.halfIdealDenom n`. This says that the complex fibre is the
abelian variety `ℂ^Φ / Φ(I⁻¹)` with complex multiplication by `E`. -/
def HasCMUniformisation (P : Parameters k) (n : ℕ) : Prop :=
  ∃ u : Uniformisation ((Over.pullback (complexBase σ)).obj M.group)
    (InfinitePlace (P.E n) × Unit → ℂ), u.lattice = realLattice (P.E n) Unit

/-- **The fields `expMap`, `holomorphic`, `period` of the cubical vacuum input.** If the complex
fibre of the model is uniformised with period lattice the image of the inverse half-ideal
(`HasCMUniformisation`), there is an additive map from `ℂ^(Φ × Unit)` to the points of the group
over the complex base, holomorphic at every point, vanishing on the vectors `realImage l` with
`l ()` in the inverse of `I_F 𝓞_E * J`; moreover its kernel is exactly the lattice of the Weil
dictionary and it is surjective. -/
theorem exists_expMap_holomorphic_period {P : Parameters k} {n : ℕ}
    (hu : HasCMUniformisation σ M P n) :
    ∃ expMap : (InfinitePlace (P.E n) × Unit → ℂ) →+ (Over.mk (complexBase σ) ⟶ M.group),
      (∀ z, HolomorphicAt (fun w ↦ (expMap w).left) z) ∧
      (∀ l : Unit → P.E n,
        l () ∈ ((((P.bottomHalfIdealDenom).map (algebraMap (𝓞 P.F) (𝓞 (P.E n))) *
          P.relHalfIdealDenom n : Ideal (𝓞 (P.E n))) :
          FractionalIdeal (𝓞 (P.E n))⁰ (P.E n)))⁻¹ → expMap (realImage l) = 0) ∧
      (∀ z, expMap z = 0 ↔ z ∈ realLattice (P.E n) Unit) ∧ Function.Surjective expMap := by
  obtain ⟨u, hlat⟩ := hu
  obtain ⟨expMap, h_hol, h_ker, h_surj⟩ :=
    exists_expMap_of_uniformisation (New.Variety.isGroupBaseChange_counit (complexBase σ)) u
  refine ⟨expMap, h_hol, fun l hl ↦ ?_, fun z ↦ by rw [h_ker, hlat], h_surj⟩
  rw [h_ker, hlat]
  refine mem_realLattice.2 ⟨l, (mem_idealLattice_unit_iff_mem_halfIdeal l).2 ?_, rfl⟩
  rw [P.halfIdealDenom_eq_map_bottom_mul_rel]
  exact hl

/-- The uniformising map of the model given by its complex uniformisation with half-ideal periods
(`HasCMUniformisation`): the field `expMap` of the cubical vacuum input. -/
def cmExpMap {P : Parameters k} {n : ℕ} (hu : HasCMUniformisation σ M P n) :
    (InfinitePlace (P.E n) × Unit → ℂ) →+ (Over.mk (complexBase σ) ⟶ M.group) :=
  (exists_expMap_holomorphic_period hu).choose

/-- The uniformising map `cmExpMap` is holomorphic at every point: the field `holomorphic` of the
cubical vacuum input. -/
theorem holomorphicAt_cmExpMap {P : Parameters k} {n : ℕ} (hu : HasCMUniformisation σ M P n)
    (z : InfinitePlace (P.E n) × Unit → ℂ) :
    HolomorphicAt (fun w ↦ (cmExpMap hu w).left) z :=
  (exists_expMap_holomorphic_period hu).choose_spec.1 z

/-- The uniformising map `cmExpMap` vanishes on the image of the inverse of `I_F 𝓞_E * J`: the
field `period` of the cubical vacuum input. -/
theorem cmExpMap_period {P : Parameters k} {n : ℕ} (hu : HasCMUniformisation σ M P n)
    (l : Unit → P.E n)
    (hl : l () ∈ ((((P.bottomHalfIdealDenom).map (algebraMap (𝓞 P.F) (𝓞 (P.E n))) *
      P.relHalfIdealDenom n : Ideal (𝓞 (P.E n))) :
      FractionalIdeal (𝓞 (P.E n))⁰ (P.E n)))⁻¹) :
    cmExpMap hu (realImage l) = 0 :=
  (exists_expMap_holomorphic_period hu).choose_spec.2.1 l hl

/-- The kernel of the uniformising map `cmExpMap` is exactly the lattice of the Weil dictionary:
the map is not degenerate. -/
theorem cmExpMap_eq_zero_iff {P : Parameters k} {n : ℕ} (hu : HasCMUniformisation σ M P n)
    (z : InfinitePlace (P.E n) × Unit → ℂ) :
    cmExpMap hu z = 0 ↔ z ∈ realLattice (P.E n) Unit :=
  (exists_expMap_holomorphic_period hu).choose_spec.2.2.1 z

/-- Every point of the group of the model over the complex base is a value of `cmExpMap`. -/
theorem surjective_cmExpMap {P : Parameters k} {n : ℕ} (hu : HasCMUniformisation σ M P n) :
    Function.Surjective (cmExpMap hu) :=
  (exists_expMap_holomorphic_period hu).choose_spec.2.2.2

end Datum

end ERH.VacuumDescent.CubicalFibreModel
