import Conjectures.Liuxiv.WeilPlaceConjugacy
import Mathlib.GroupTheory.DoubleCoset

noncomputable section
namespace Liuxiv.PlaceDoubleCosets
open Liuxiv.AbsoluteInertia Liuxiv.FunctionFieldWeilProjection
open IsLocalRing ValuationOrbit WeilPlaceConjugacy
open scoped Pointwise

variable {k F : Type} [Field k] [Field F] [Algebra k F]
    (v : GlobalFunctionFieldPlace k F) (A : Above v)
    (E : IntermediateField F (SeparableClosure F)) [FiniteDimensional F E]

abbrev Fiber := {w : GlobalFunctionFieldPlace k E //
  ∀ x : F, algebraMap F E x ∈ w.valSubring ↔ x ∈ v.valSubring}

abbrev Index := DoubleCoset.Quotient
  (A.val.decompositionSubgroup F : Set (Absolute F)) (E.fixingSubgroup : Set (Absolute F))

def cls (r : Absolute F) : Index v A E :=
  DoubleCoset.mk (A.val.decompositionSubgroup F) E.fixingSubgroup r

/-! ### Step 1: Separable closure isomorphism and absolute Galois embedding -/

omit [FiniteDimensional F E] in
private theorem isSepClosure_top : IsSepClosure E (SeparableClosure F) := by
  have : Algebra.IsSeparable E (SeparableClosure F) :=
    Algebra.isSeparable_tower_top_of_isSeparable F E (SeparableClosure F)
  exact ⟨inferInstance, inferInstance⟩

omit [FiniteDimensional F E] in
private def sepEquiv : SeparableClosure E ≃ₐ[E] SeparableClosure F :=
  letI : IsSepClosure E (SeparableClosure F) := isSepClosure_top E
  IsSepClosure.equiv E (SeparableClosure E) (SeparableClosure F)

omit [FiniteDimensional F E] in
private def embedGal : Absolute E →* Absolute F where
  toFun σ := (((sepEquiv E).symm.trans σ).trans (sepEquiv E)).restrictScalars F
  map_one' := by
    apply AlgEquiv.ext
    intro x
    change sepEquiv E ((sepEquiv E).symm x) = x
    exact (sepEquiv E).apply_symm_apply x
  map_mul' σ τ := by
    apply AlgEquiv.ext
    intro x
    change sepEquiv E (σ (τ ((sepEquiv E).symm x))) =
      sepEquiv E (σ ((sepEquiv E).symm (sepEquiv E (τ ((sepEquiv E).symm x)))))
    rw [(sepEquiv E).symm_apply_apply]

omit [FiniteDimensional F E] in
private theorem embedGal_apply (σ : Absolute E) (x : SeparableClosure E) :
    embedGal E σ (sepEquiv E x) = sepEquiv E (σ x) := by
  change sepEquiv E (σ ((sepEquiv E).symm (sepEquiv E x))) = sepEquiv E (σ x)
  rw [(sepEquiv E).symm_apply_apply]

omit [FiniteDimensional F E] in
private theorem embedGal_injective : Function.Injective (embedGal E) := by
  intro σ τ h
  apply AlgEquiv.ext
  intro x
  apply (sepEquiv E).injective
  rw [← embedGal_apply E σ x, ← embedGal_apply E τ x, h]

omit [FiniteDimensional F E] in
private theorem embedGal_range : (embedGal E).range = E.fixingSubgroup := by
  ext g
  constructor
  · rintro ⟨σ, rfl⟩
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    change sepEquiv E (σ ((sepEquiv E).symm (algebraMap E (SeparableClosure F) ⟨y, hy⟩))) = y
    rw [AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes]
    rfl
  · intro hg
    have hfix : ∀ y : E, g (algebraMap E (SeparableClosure F) y) =
        algebraMap E (SeparableClosure F) y :=
      fun y => (IntermediateField.mem_fixingSubgroup_iff E g).mp hg y.val y.property
    let gE : SeparableClosure F ≃ₐ[E] SeparableClosure F :=
      { g.toRingEquiv with commutes' := hfix }
    refine ⟨((sepEquiv E).trans gE).trans (sepEquiv E).symm, ?_⟩
    apply AlgEquiv.ext
    intro x
    change sepEquiv E ((sepEquiv E).symm (g (sepEquiv E ((sepEquiv E).symm x)))) = g x
    rw [(sepEquiv E).apply_symm_apply, (sepEquiv E).apply_symm_apply]

/-! ### Step 2: Pullback places and prolongations -/

private def pullbackValSubring {K L : Type*} [Field K] [Field L]
    (R : ValuationSubring L) (f : K →+* L) : ValuationSubring K where
  toSubring := R.toSubring.comap f
  mem_or_inv_mem' x := by
    change f x ∈ R ∨ f x⁻¹ ∈ R
    rw [map_inv₀]
    exact R.mem_or_inv_mem (f x)

private theorem mem_pullbackValSubring {K L : Type*} [Field K] [Field L]
    (R : ValuationSubring L) (f : K →+* L) (x : K) :
    x ∈ pullbackValSubring R f ↔ f x ∈ R := Iff.rfl

omit [FiniteDimensional F E] in
private def inducedValSubring (r : Absolute F) : ValuationSubring E :=
  pullbackValSubring A.val (r.toRingEquiv.toRingHom.comp E.val.toRingHom)

omit [FiniteDimensional F E] in
private theorem mem_inducedValSubring (r : Absolute F) (x : E) :
    x ∈ inducedValSubring v A E r ↔ r x.val ∈ A.val := Iff.rfl

omit [FiniteDimensional F E] in
private theorem inducedValSubring_over (r : Absolute F) (x : F) :
    algebraMap F E x ∈ inducedValSubring v A E r ↔ x ∈ v.valSubring := by
  rw [mem_inducedValSubring]
  have h1 : (algebraMap F E x : SeparableClosure F) = algebraMap F (SeparableClosure F) x := rfl
  rw [h1, r.commutes x, A.property]

omit [FiniteDimensional F E] in
private def inducedPlace (r : Absolute F) : GlobalFunctionFieldPlace k E where
  valSubring := inducedValSubring v A E r
  ne_top := by
    intro htop
    apply v.ne_top
    ext x
    simp only [ValuationSubring.mem_top, iff_true]
    rw [← inducedValSubring_over v A E r x, htop]
    exact ValuationSubring.mem_top _
  isTrivialOn := by
    refine ⟨fun c hc => ?_⟩
    have hv : v.valSubring.valuation (algebraMap k F c) = 1 :=
      Valuation.IsTrivialOn.eq_one (v := v.valSubring.valuation) c hc
    have hmem : algebraMap k F c ∈ v.valSubring :=
      v.valSubring.mem_of_valuation_le_one _ hv.le
    have hinv : (algebraMap k F c)⁻¹ ∈ v.valSubring := by
      rw [← map_inv₀]
      have hv' : v.valSubring.valuation (algebraMap k F c⁻¹) = 1 :=
        Valuation.IsTrivialOn.eq_one (v := v.valSubring.valuation) c⁻¹ (inv_ne_zero hc)
      exact v.valSubring.mem_of_valuation_le_one _ hv'.le
    have h1 : algebraMap k E c ∈ inducedValSubring v A E r := by
      rw [IsScalarTower.algebraMap_apply k F E, inducedValSubring_over]
      exact hmem
    have h2 : (algebraMap k E c)⁻¹ ∈ inducedValSubring v A E r := by
      rw [IsScalarTower.algebraMap_apply k F E, ← map_inv₀, inducedValSubring_over]
      exact hinv
    have hle : (inducedValSubring v A E r).valuation (algebraMap k E c) ≤ 1 :=
      (ValuationSubring.valuation_le_one_iff _ _).mpr h1
    have hge : 1 ≤ (inducedValSubring v A E r).valuation (algebraMap k E c) := by
      have h2' : (inducedValSubring v A E r).valuation (algebraMap k E c)⁻¹ ≤ 1 :=
        (ValuationSubring.valuation_le_one_iff _ _).mpr h2
      rw [map_inv₀] at h2'
      have hne : (inducedValSubring v A E r).valuation (algebraMap k E c) ≠ 0 := by
        rw [ne_eq, Valuation.zero_iff]
        exact (map_ne_zero (algebraMap k E)).mpr hc
      exact (inv_le_one₀ (zero_lt_iff.mpr hne)).mp h2'
    exact le_antisymm hle hge

omit [FiniteDimensional F E] in
private def inducedFiber (r : Absolute F) : Fiber v E :=
  ⟨inducedPlace v A E r, inducedValSubring_over v A E r⟩

omit [FiniteDimensional F E] in
private def inducedAbove (r : Absolute F) : Above (inducedPlace v A E r) :=
  ⟨pullbackValSubring A.val (r.toRingEquiv.toRingHom.comp (sepEquiv E).toRingEquiv.toRingHom), by
    intro x
    rw [mem_pullbackValSubring]
    change r (sepEquiv E (algebraMap E (SeparableClosure E) x)) ∈ A.val ↔ r x.val ∈ A.val
    rw [(sepEquiv E).commutes x]
    rfl⟩

omit [FiniteDimensional F E] in
private theorem mem_inducedAbove (r : Absolute F) (x : SeparableClosure E) :
    x ∈ (inducedAbove v A E r).val ↔ r (sepEquiv E x) ∈ A.val := Iff.rfl

omit [FiniteDimensional F E] in
private theorem globalPlace_ext {u₁ u₂ : GlobalFunctionFieldPlace k E}
    (h : u₁.valSubring = u₂.valSubring) : u₁ = u₂ := by
  cases u₁; cases u₂; simp only [GlobalFunctionFieldPlace.mk.injEq]; exact h

/-! ### Step 3: Double coset bijection and finiteness of the fiber -/

private theorem decomp_mem_iff (d : Absolute F) (hd : d ∈ A.val.decompositionSubgroup F)
    (y : SeparableClosure F) : d y ∈ A.val ↔ y ∈ A.val := by
  have hst : d • A.val = A.val := hd
  constructor
  · intro hy
    have h1 : d⁻¹ • (d y) ∈ d⁻¹ • A.val :=
      ValuationSubring.smul_mem_pointwise_smul d⁻¹ (d y) A.val hy
    have hinv : d⁻¹ • A.val = A.val := by
      calc d⁻¹ • A.val = d⁻¹ • (d • A.val) := by rw [hst]
        _ = A.val := inv_smul_smul d A.val
    rw [hinv] at h1
    have h2 : d⁻¹ • (d y) = y := d.symm_apply_apply y
    rwa [h2] at h1
  · intro hy
    have h1 : d • y ∈ d • A.val := ValuationSubring.smul_mem_pointwise_smul d y A.val hy
    rwa [hst] at h1

omit [FiniteDimensional F E] in
private def doubleCosetToFiber : Index v A E → Fiber v E :=
  Quotient.lift (inducedFiber v A E) (by
    intro r₁ r₂ hrel
    have hrel' : (DoubleCoset.setoid (A.val.decompositionSubgroup F : Set (Absolute F))
        (E.fixingSubgroup : Set (Absolute F))) r₁ r₂ := hrel
    rw [DoubleCoset.rel_iff] at hrel'
    obtain ⟨d, hd, h, hh, heq⟩ := hrel'
    apply Subtype.ext
    apply globalPlace_ext
    ext x
    change r₁ x.val ∈ A.val ↔ r₂ x.val ∈ A.val
    have h1 : r₂ x.val = d (r₁ (h x.val)) := by
      rw [heq]
      rfl
    have hfix : h x.val = x.val :=
      (IntermediateField.mem_fixingSubgroup_iff E h).mp hh x.val x.property
    rw [h1, hfix, decomp_mem_iff v A d hd])

omit [FiniteDimensional F E] in
private theorem doubleCosetToFiber_surjective :
    Function.Surjective (doubleCosetToFiber v A E) := by
  intro u
  let f : u.val.valSubring →+* SeparableClosure F :=
    E.val.toRingHom.comp u.val.valSubring.subtype
  obtain ⟨W_ring, hW_le, _⟩ := exists_factor_valuationRing f
  have hW_E : ∀ x : E, x.val ∈ W_ring ↔ x ∈ u.val.valSubring := by
    intro x
    refine ⟨?_, fun hx => hW_le ⟨x, hx⟩⟩
    intro hi
    rcases u.val.valSubring.mem_or_inv_mem x with hx | hx
    · exact hx
    by_cases hz : x = 0
    · simp [hz]
    have hu : IsUnit (⟨x⁻¹, hx⟩ : u.val.valSubring) := by
      apply IsUnit.of_map (f.codRestrict W_ring.toSubring hW_le)
      refine isUnit_iff_exists_inv.mpr ⟨⟨x.val, hi⟩, Subtype.ext ?_⟩
      change E.val x⁻¹ * x.val = 1
      rw [map_inv₀]
      exact inv_mul_cancel₀ (fun h0 => hz (Subtype.ext h0))
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
    have hxy : x⁻¹ * y.val = 1 := congrArg Subtype.val hy
    have he := inv_eq_of_mul_eq_one_right hxy
    rw [inv_inv] at he
    exact he.symm ▸ y.property
  have hW : ∀ x : F, algebraMap F (SeparableClosure F) x ∈ W_ring ↔ x ∈ v.valSubring := by
    intro x
    have h1 : algebraMap F (SeparableClosure F) x = (algebraMap F E x : SeparableClosure F) := rfl
    rw [h1, hW_E, u.property]
  let W : Above v := ⟨W_ring, hW⟩
  obtain ⟨r, hr⟩ := field_move v W A
  refine ⟨cls v A E r, ?_⟩
  apply Subtype.ext
  apply globalPlace_ext
  ext x
  change r x.val ∈ A.val ↔ x ∈ u.val.valSubring
  rw [← hr, ValuationSubring.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, hy, hyr⟩
    have hxy : y = x.val := r.injective hyr
    rw [hxy] at hy
    exact (hW_E x).mp hy
  · intro hx
    exact ⟨x.val, (hW_E x).mpr hx, rfl⟩

omit [FiniteDimensional F E] in
private theorem doubleCosetToFiber_injective :
    Function.Injective (doubleCosetToFiber v A E) := by
  intro c₁ c₂ heq
  refine Quotient.inductionOn₂ c₁ c₂ (fun r₁ r₂ h => ?_) heq
  have hplace : inducedPlace v A E r₁ = inducedPlace v A E r₂ := congrArg Subtype.val h
  let B₁ : Above (inducedPlace v A E r₁) := inducedAbove v A E r₁
  let B₂ : Above (inducedPlace v A E r₁) :=
    ⟨(inducedAbove v A E r₂).val, fun x => by
      rw [(inducedAbove v A E r₂).property, hplace]⟩
  obtain ⟨σ, hσ⟩ := field_move (inducedPlace v A E r₁) B₁ B₂
  let h_el : Absolute F := embedGal E σ
  have hh : h_el ∈ E.fixingSubgroup := by
    rw [← embedGal_range E]
    exact ⟨σ, rfl⟩
  let d : Absolute F := r₁ * h_el⁻¹ * r₂⁻¹
  have hd : d ∈ A.val.decompositionSubgroup F := by
    apply MulAction.mem_stabilizer_iff.mpr
    ext y
    rw [ValuationSubring.mem_smul_pointwise_iff_exists]
    have hiff : ∀ z : SeparableClosure F, (r₁ * h_el⁻¹) z ∈ A.val ↔ r₂ z ∈ A.val := by
      intro z
      let x : SeparableClosure E := (sepEquiv E).symm z
      have hz : sepEquiv E x = z := (sepEquiv E).apply_symm_apply z
      have hx1 : σ⁻¹ x ∈ B₁.val ↔ x ∈ B₂.val := by
        rw [← hσ, ValuationSubring.mem_smul_pointwise_iff_exists]
        constructor
        · intro hx'
          exact ⟨σ⁻¹ x, hx', by change σ (σ.symm x) = x; exact σ.apply_symm_apply x⟩
        · rintro ⟨w, hw, hwx⟩
          have : w = σ⁻¹ x := by
            rw [← hwx]; change w = σ.symm (σ w); exact (σ.symm_apply_apply w).symm
          exact this ▸ hw
      have hLHS : σ⁻¹ x ∈ B₁.val ↔ (r₁ * h_el⁻¹) z ∈ A.val := by
        rw [mem_inducedAbove]
        have hstep : sepEquiv E (σ⁻¹ x) = h_el⁻¹ z := by
          rw [← hz, ← embedGal_apply E σ⁻¹ x]
          change (embedGal E σ⁻¹) (sepEquiv E x) = (embedGal E σ)⁻¹ (sepEquiv E x)
          rw [map_inv]
        rw [hstep]
        rfl
      have hRHS : x ∈ B₂.val ↔ r₂ z ∈ A.val := by
        change r₂ (sepEquiv E x) ∈ A.val ↔ r₂ z ∈ A.val
        rw [hz]
      rw [← hLHS, ← hRHS]
      exact hx1
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h1 := (hiff (r₂⁻¹ w)).mpr (by
        have hrr : r₂ (r₂⁻¹ w) = w := r₂.apply_symm_apply w
        rwa [hrr])
      simpa only [d, AlgEquiv.smul_def, AlgEquiv.mul_apply] using h1
    · intro hy
      refine ⟨d⁻¹ y, ?_, by change d (d.symm y) = y; exact d.apply_symm_apply y⟩
      have h2 := (hiff (r₂⁻¹ (d⁻¹ y))).mp (by
        have hcalc : (r₁ * h_el⁻¹) (r₂⁻¹ (d⁻¹ y)) = y := by
          change ((r₁ * h_el⁻¹) * r₂⁻¹ * d⁻¹) y = y
          have : (r₁ * h_el⁻¹) * r₂⁻¹ * d⁻¹ = 1 := by simp only [d, mul_inv_cancel]
          rw [this]; rfl
        rwa [hcalc])
      have hrr : r₂ (r₂⁻¹ (d⁻¹ y)) = d⁻¹ y := r₂.apply_symm_apply (d⁻¹ y)
      rwa [hrr] at h2
  apply Quotient.sound
  change (DoubleCoset.setoid (A.val.decompositionSubgroup F : Set (Absolute F))
    (E.fixingSubgroup : Set (Absolute F))) r₁ r₂
  rw [DoubleCoset.rel_iff]
  refine ⟨d⁻¹, Subgroup.inv_mem _ hd, h_el⁻¹, Subgroup.inv_mem _ hh, ?_⟩
  dsimp only [d]
  group

omit [FiniteDimensional F E] in
private def doubleCosetEquiv : Index v A E ≃ Fiber v E :=
  Equiv.ofBijective (doubleCosetToFiber v A E)
    ⟨doubleCosetToFiber_injective v A E, doubleCosetToFiber_surjective v A E⟩

private theorem finite_algHom_E : Finite (E →ₐ[F] SeparableClosure F) := by
  classical
  let b := Module.finBasis F E
  let R := fun i => ((minpoly F (b i)).aroots (SeparableClosure F)).toFinset
  let φ : (E →ₐ[F] SeparableClosure F) → (∀ i, {x : SeparableClosure F // x ∈ R i}) :=
    fun f i => ⟨f (b i), by
      apply Multiset.mem_toFinset.mpr
      rw [Polynomial.mem_aroots, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
      exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral (b i)), rfl⟩⟩
  have hφ : Function.Injective φ := by
    intro f g hfg
    apply AlgHom.toLinearMap_injective
    apply b.ext
    intro i
    exact congrArg Subtype.val (congrFun hfg i)
  exact Finite.of_injective φ hφ

private theorem finite_index : Finite (Index v A E) := by
  let f : Absolute F ⧸ E.fixingSubgroup → (E →ₐ[F] SeparableClosure F) :=
    Quotient.lift (fun r => r.toAlgHom.comp E.val) (by
      intro r₁ r₂ hrel
      have hrel' : QuotientGroup.leftRel E.fixingSubgroup r₁ r₂ := hrel
      rw [QuotientGroup.leftRel_apply] at hrel'
      apply AlgHom.ext
      intro x
      have hfix : (r₁⁻¹ * r₂) x.val = x.val :=
        (IntermediateField.mem_fixingSubgroup_iff E _).mp hrel' x.val x.property
      have h2 : r₁ ((r₁⁻¹ * r₂) x.val) = r₁ x.val := congrArg r₁ hfix
      have h3 : r₁ ((r₁⁻¹ * r₂) x.val) = r₂ x.val := by
        change r₁ (r₁.symm (r₂ x.val)) = r₂ x.val
        exact r₁.apply_symm_apply (r₂ x.val)
      exact h2.symm.trans h3)
  have hf : Function.Injective f := by
    intro q₁ q₂ h
    refine Quotient.inductionOn₂ q₁ q₂ (fun r₁ r₂ heq => ?_) h
    apply Quotient.sound
    change QuotientGroup.leftRel E.fixingSubgroup r₁ r₂
    rw [QuotientGroup.leftRel_apply, IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have hxy : r₁ y = r₂ y := DFunLike.congr_fun heq ⟨y, hy⟩
    change r₁.symm (r₂ y) = y
    rw [← hxy, r₁.symm_apply_apply]
  have : Finite (E →ₐ[F] SeparableClosure F) := finite_algHom_E E
  have : Finite (Absolute F ⧸ E.fixingSubgroup) := Finite.of_injective f hf
  let π : Absolute F ⧸ E.fixingSubgroup → Index v A E :=
    Quotient.lift (cls v A E) (by
      intro r₁ r₂ hrel
      have hrel' : QuotientGroup.leftRel E.fixingSubgroup r₁ r₂ := hrel
      rw [QuotientGroup.leftRel_apply] at hrel'
      apply Quotient.sound
      change (DoubleCoset.setoid (A.val.decompositionSubgroup F : Set (Absolute F))
        (E.fixingSubgroup : Set (Absolute F))) r₁ r₂
      rw [DoubleCoset.rel_iff]
      refine ⟨1, Subgroup.one_mem _, r₁⁻¹ * r₂, hrel', ?_⟩
      group)
  have hπ : Function.Surjective π := by
    intro c
    refine Quotient.inductionOn c (fun r => ⟨QuotientGroup.mk r, rfl⟩)
  exact Finite.of_surjective π hπ

/-! ### Step 4: Residue field degree and finiteness -/

private theorem residueField_finite_and_card_abs
    {E₀ : Type} [Field E₀] [Algebra k E₀] [Algebra F E₀] [FiniteDimensional F E₀]
    (u : GlobalFunctionFieldPlace k E₀)
    (hover : ∀ x : F, algebraMap F E₀ x ∈ u.valSubring ↔ x ∈ v.valSubring)
    (fin : Finite v.residueField) :
    ∃ d : ℕ, Finite u.residueField ∧ 0 < d ∧
      Nat.card u.residueField = Nat.card v.residueField ^ d := by
  let fR : v.valSubring →+* u.valSubring :=
    ((algebraMap F E₀).comp v.valSubring.subtype).codRestrict u.valSubring.toSubring
      (fun x => (hover x.val).mpr x.property)
  have : IsLocalHom fR := by
    constructor
    intro a ha
    rw [isUnit_iff_exists_inv] at ha ⊢
    obtain ⟨b, hb⟩ := ha
    have ha0 : a.val ≠ 0 := by
      intro h0
      have : fR a = 0 := Subtype.ext (by change algebraMap F E₀ a.val = 0; rw [h0, map_zero])
      rw [this, zero_mul] at hb
      exact zero_ne_one hb
    have hinv : a.val⁻¹ ∈ v.valSubring := by
      rw [← hover, map_inv₀]
      have hbe : algebraMap F E₀ a.val * b.val = 1 := congrArg Subtype.val hb
      have hbeq : (algebraMap F E₀ a.val)⁻¹ = b.val := inv_eq_of_mul_eq_one_right hbe
      rw [hbeq]
      exact b.property
    exact ⟨⟨a.val⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩
  let φ : v.residueField →+* u.residueField := ResidueField.map fR
  let : Algebra v.residueField u.residueField := φ.toAlgebra
  have hlin : ∀ {ι : Type} [Fintype ι] (y : ι → u.valSubring),
      LinearIndependent v.residueField (fun i => residue u.valSubring (y i)) →
      LinearIndependent F (fun i => (y i).val) := by
    classical
    intro ι _ y hli
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    let S : Finset ι := Finset.univ.filter (fun i => c i ≠ 0)
    have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    obtain ⟨j, hjS, hjmax⟩ := S.exists_max_image (fun i => v.valSubring.valuation (c i)) hS
    have hj0 : c j ≠ 0 := (Finset.mem_filter.mp hjS).2
    have hrat : ∀ i, c i * (c j)⁻¹ ∈ v.valSubring := by
      intro i
      by_cases hi : c i = 0
      · simp [hi]
      · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have hle := hjmax i hiS
        apply v.valSubring.mem_of_valuation_le_one
        rw [map_mul, map_inv₀]
        exact mul_inv_le_one_of_le₀ hle zero_le
    let a : ι → v.valSubring := fun i => ⟨c i * (c j)⁻¹, hrat i⟩
    have hsum_u : ∑ i : ι, fR (a i) * y i = 0 := by
      apply Subtype.ext
      change u.valSubring.subtype (∑ i : ι, fR (a i) * y i) = 0
      rw [map_sum]
      have hterm : ∀ i, u.valSubring.subtype (fR (a i) * y i) =
          algebraMap F E₀ (c j)⁻¹ * (c i • (y i).val) := by
        intro i
        change algebraMap F E₀ (c i * (c j)⁻¹) * (y i).val = _
        rw [map_mul, Algebra.smul_def]
        ring
      simp_rw [hterm, ← Finset.mul_sum, hc, mul_zero]
    have hsum_res : ∑ i : ι, (residue v.valSubring (a i)) • residue u.valSubring (y i) = 0 := by
      have h0 : residue u.valSubring (∑ i : ι, fR (a i) * y i) = 0 := by
        rw [hsum_u, map_zero]
      rw [map_sum] at h0
      rw [← h0]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul]
      change φ (residue v.valSubring (a i)) * residue u.valSubring (y i) = _
      rw [ResidueField.map_residue]
    have haj : residue v.valSubring (a j) = 0 :=
      (Fintype.linearIndependent_iff.mp hli) (fun i => residue v.valSubring (a i)) hsum_res j
    have haj1 : a j = 1 := Subtype.ext (mul_inv_cancel₀ hj0)
    rw [haj1, map_one] at haj
    exact one_ne_zero haj
  have hfd : FiniteDimensional v.residueField u.residueField := by
    let b := Module.Basis.ofVectorSpace v.residueField u.residueField
    suffices hfin_idx : Finite (Module.Basis.ofVectorSpaceIndex v.residueField u.residueField) by
      exact Module.Finite.of_basis b
    by_contra hinf
    have : Infinite (Module.Basis.ofVectorSpaceIndex v.residueField u.residueField) :=
      not_finite_iff_infinite.mp hinf
    let n := Module.finrank F E₀ + 1
    let emb : Fin n ↪ Module.Basis.ofVectorSpaceIndex v.residueField u.residueField :=
      (Fin.valEmbedding).trans (Infinite.natEmbedding _)
    have hli_b : LinearIndependent v.residueField (fun i : Fin n => b (emb i)) :=
      b.linearIndependent.comp emb emb.injective
    choose y hy using fun i : Fin n => residue_surjective (b (emb i))
    have hli_y : LinearIndependent v.residueField (fun i : Fin n => residue u.valSubring (y i)) := by
      simpa only [hy] using hli_b
    have hli_F : LinearIndependent F (fun i : Fin n => (y i).val) := hlin y hli_y
    have hcard := hli_F.fintype_card_le_finrank
    simp only [Fintype.card_fin, n] at hcard
    omega
  let d := Module.finrank v.residueField u.residueField
  refine ⟨d, Module.finite_of_finite v.residueField, Module.finrank_pos, ?_⟩
  exact Module.natCard_eq_pow_finrank (K := v.residueField) (V := u.residueField)

/-! ### Step 5: Abstract transport of decomposition group, inertia, and geometric Frobenius -/

private theorem pow_frob_action (φ : A.val.decompositionSubgroup F)
    (hφ : IsGeometricFrob v A φ) (d : ℕ) (z : ResidueField A.val) :
    (φ ^ d)⁻¹ • z = z ^ (Nat.card v.residueField ^ d) := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_inv_rev, mul_smul, hφ, ih, ← pow_mul, pow_succ]

private theorem exists_frob_of_finite {k₀ E₀ : Type*} [Field k₀] [Field E₀] [Algebra k₀ E₀]
    (u : GlobalFunctionFieldPlace k₀ E₀) (B : Above u) (hfin : Finite u.residueField) :
    ∃ g : B.val.decompositionSubgroup E₀, IsGeometricFrob u B g := by
  let P := maximalIdeal u.valSubring
  let Q := prime u B
  have : Q.IsPrime := RingHom.ker_isPrime _
  have : Q.LiesOver P := lies u B
  have := integral u B
  have : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q P
  let := Ideal.Quotient.field P
  let := Ideal.Quotient.field Q
  have : Finite (u.valSubring ⧸ P) := hfin
  let := Fintype.ofFinite (u.valSubring ⧸ P)
  have : Algebra.IsIntegral (u.valSubring ⧸ P) (orbitRing u B ⧸ Q) := by infer_instance
  have : Algebra.IsAlgebraic (u.valSubring ⧸ P) (orbitRing u B ⧸ Q) :=
    ⟨fun x => (Algebra.IsIntegral.isIntegral x).isAlgebraic⟩
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (u.valSubring ⧸ P) (orbitRing u B ⧸ Q)
  let : TopologicalSpace (orbitRing u B) := ⊥
  have : DiscreteTopology (orbitRing u B) := ⟨rfl⟩
  have := action_continuous u B
  obtain ⟨g₀, hg₀⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Absolute E₀) P Q σ
  have hs : ∀ b : orbitRing u B,
      reduce u B (g₀.val • b) = reduce u B b ^ Nat.card u.residueField := by
    intro b
    have he := DFunLike.congr_fun hg₀ (Ideal.Quotient.mk Q b)
    rw [Ideal.Quotient.stabilizerHom_apply] at he
    change Ideal.Quotient.mk Q (g₀.val • b) =
      Ideal.Quotient.mk Q b ^ Fintype.card (u.valSubring ⧸ P) at he
    rw [← map_pow, ← Nat.card_eq_fintype_card] at he
    have he' : g₀.val • b - b ^ Nat.card u.residueField ∈ Q := Ideal.Quotient.eq.mp he
    change reduce u B _ = 0 at he'
    rwa [map_sub, map_pow, sub_eq_zero] at he'
  have hg : g₀.val ∈ B.val.decompositionSubgroup E₀ := by
    apply stabilizes u B
    intro b
    rw [hs, pow_ne_zero_iff (Nat.card_pos (α := u.residueField)).ne']
  let g : B.val.decompositionSubgroup E₀ := ⟨g₀.val, hg⟩
  have hm (b : orbitRing u B) : g • reduce u B b = reduce u B b ^ Nat.card u.residueField := by
    change g • residue B.val ⟨b.val, mem_base u B b⟩ = _
    rw [← ResidueField.residue_smul]
    exact hs b
  refine ⟨g⁻¹, fun z => ?_⟩
  rw [inv_inv]
  obtain ⟨x, rfl⟩ := residue_surjective z
  obtain ⟨a, b, hn, hi, ha⟩ := clear_denominator u B x.val x.property
  have he : residue B.val x * reduce u B b = reduce u B a := by
    change _ * residue B.val ⟨b.val, mem_base u B b⟩ = residue B.val ⟨a.val, mem_base u B a⟩
    rw [← map_mul]
    exact congrArg _ (Subtype.ext ha)
  apply mul_right_cancel₀ (pow_ne_zero (Nat.card u.residueField) ((reduce_ne u B b).mpr ⟨hn, hi⟩))
  rw [← mul_pow, he, ← hm b, ← smul_mul', he, hm a]

private theorem abstract_transport
    {E₀ : Type} [Field E₀] [Algebra k E₀]
    (u : GlobalFunctionFieldPlace k E₀) (B : Above u)
    (eR : SeparableClosure E₀ ≃+* SeparableClosure F)
    (ι : Absolute E₀ →* Absolute F) (r : Absolute F)
    (hι : ∀ σ x, ι σ (eR x) = eR (σ x))
    (hB : ∀ x, x ∈ B.val ↔ r (eR x) ∈ A.val)
    (d : ℕ) (hcard : Nat.card u.residueField = Nat.card v.residueField ^ d) :
    (∀ σ, σ ∈ B.val.decompositionSubgroup E₀ ↔
      r * ι σ * r⁻¹ ∈ A.val.decompositionSubgroup F) ∧
    (∀ σ, σ ∈ inertia B.val ↔ r * ι σ * r⁻¹ ∈ inertia A.val) ∧
    ∀ φ ψ, IsGeometricFrob v A φ → IsGeometricFrob u B ψ →
      r * ι ψ.val * r⁻¹ * (φ.val ^ d)⁻¹ ∈ inertia A.val := by
  let re : B.val ≃+* A.val :=
    { toFun := fun x => ⟨r (eR x.val), (hB x.val).mp x.property⟩
      invFun := fun y => ⟨eR.symm (r.symm y.val), (hB _).mpr (by
        rw [eR.apply_symm_apply, r.apply_symm_apply]; exact y.property)⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  have hre_apply : ∀ x : B.val, (re x).val = r (eR x.val) := fun _ => rfl
  have hdecomp : ∀ σ : Absolute E₀,
      σ ∈ B.val.decompositionSubgroup E₀ ↔ r * ι σ * r⁻¹ ∈ A.val.decompositionSubgroup F := by
    intro σ
    constructor
    · intro hσ
      apply MulAction.mem_stabilizer_iff.mpr
      ext y
      rw [ValuationSubring.mem_smul_pointwise_iff_exists]
      constructor
      · rintro ⟨w, hw, rfl⟩
        change (r * ι σ * r⁻¹) w ∈ A.val
        have hrr : r (r⁻¹ w) = w := r.apply_symm_apply w
        have hx : eR.symm (r⁻¹ w) ∈ B.val := (hB _).mpr (by rwa [eR.apply_symm_apply, hrr])
        have hσx : σ (eR.symm (r⁻¹ w)) ∈ B.val := by
          have hst : σ • B.val = B.val := hσ
          rw [← hst]
          exact ValuationSubring.smul_mem_pointwise_smul σ _ _ hx
        have hval : (r * ι σ * r⁻¹) w = r (eR (σ (eR.symm (r⁻¹ w)))) := by
          change r (ι σ (r⁻¹ w)) = _
          rw [← hι σ, eR.apply_symm_apply]
        rw [hval]
        exact (hB _).mp hσx
      · intro hy
        refine ⟨(r * ι σ * r⁻¹)⁻¹ y, ?_, AlgEquiv.apply_symm_apply _ y⟩
        have hinv : (r * ι σ * r⁻¹)⁻¹ = r * ι σ⁻¹ * r⁻¹ := by rw [map_inv]; group
        rw [hinv]
        have hrr : r (r⁻¹ y) = y := r.apply_symm_apply y
        have hx : eR.symm (r⁻¹ y) ∈ B.val := (hB _).mpr (by rwa [eR.apply_symm_apply, hrr])
        have hst : σ⁻¹ • B.val = B.val := by
          have hst0 : σ • B.val = B.val := hσ
          calc σ⁻¹ • B.val = σ⁻¹ • (σ • B.val) := by rw [hst0]
            _ = B.val := inv_smul_smul σ B.val
        have hσx : σ⁻¹ (eR.symm (r⁻¹ y)) ∈ B.val := by
          rw [← hst]
          exact ValuationSubring.smul_mem_pointwise_smul σ⁻¹ _ _ hx
        have hval : (r * ι σ⁻¹ * r⁻¹) y = r (eR (σ⁻¹ (eR.symm (r⁻¹ y)))) := by
          change r (ι σ⁻¹ (r⁻¹ y)) = _
          rw [← hι σ⁻¹, eR.apply_symm_apply]
        rw [hval]
        exact (hB _).mp hσx
    · intro hτ
      apply MulAction.mem_stabilizer_iff.mpr
      ext x
      rw [ValuationSubring.mem_smul_pointwise_iff_exists]
      constructor
      · rintro ⟨w, hw, rfl⟩
        change σ w ∈ B.val
        rw [hB, ← hι σ w]
        have heq : r (ι σ (eR w)) = (r * ι σ * r⁻¹) (r (eR w)) := by
          change _ = r (ι σ (r⁻¹ (r (eR w))))
          have hrr : r⁻¹ (r (eR w)) = eR w := r.symm_apply_apply (eR w)
          rw [hrr]
        rw [heq]
        exact (decomp_mem_iff v A _ hτ _).mpr ((hB w).mp hw)
      · intro hx
        refine ⟨σ⁻¹ x, ?_, σ.apply_symm_apply x⟩
        rw [hB, ← hι σ⁻¹ x]
        have hinv : (r * ι σ * r⁻¹)⁻¹ = r * ι σ⁻¹ * r⁻¹ := by rw [map_inv]; group
        have heq : r (ι σ⁻¹ (eR x)) = (r * ι σ * r⁻¹)⁻¹ (r (eR x)) := by
          rw [hinv]
          change _ = r (ι σ⁻¹ (r⁻¹ (r (eR x))))
          have hrr : r⁻¹ (r (eR x)) = eR x := r.symm_apply_apply (eR x)
          rw [hrr]
        rw [heq]
        exact (decomp_mem_iff v A _ (Subgroup.inv_mem _ hτ) _).mpr ((hB x).mp hx)
  let moveD : B.val.decompositionSubgroup E₀ → A.val.decompositionSubgroup F :=
    fun s => ⟨r * ι s.val * r⁻¹, (hdecomp s.val).mp s.property⟩
  let eRes : ResidueField B.val ≃+* ResidueField A.val := ResidueField.mapEquiv re
  have htrans : ∀ (s : B.val.decompositionSubgroup E₀) (z : ResidueField B.val),
      moveD s • eRes z = eRes (s • z) := by
    intro s z
    obtain ⟨x, rfl⟩ := residue_surjective z
    have : IsLocalHom re.toRingHom := IsLocalHom.of_surjective re.toRingHom re.surjective
    have he (y : B.val) : eRes (residue B.val y) = residue A.val (re y) :=
      ResidueField.map_residue re.toRingHom y
    rw [← ResidueField.residue_smul, he, he, ← ResidueField.residue_smul]
    apply congrArg (residue A.val)
    apply Subtype.ext
    change (r * ι s.val * r⁻¹) (re x).val = (re (s • x)).val
    rw [hre_apply, hre_apply]
    change r (ι s.val (r⁻¹ (r (eR x.val)))) = r (eR (s.val x.val))
    have hrr : r⁻¹ (r (eR x.val)) = eR x.val := r.symm_apply_apply (eR x.val)
    rw [hrr, hι s.val x.val]
  refine ⟨hdecomp, ?_, ?_⟩
  · intro σ
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨moveD s, MonoidHom.mem_ker.mpr ?_, rfl⟩
      apply RingEquiv.ext
      intro z
      obtain ⟨y, rfl⟩ := eRes.surjective z
      have h : s • y = y := DFunLike.congr_fun (MonoidHom.mem_ker.mp hs) y
      exact (htrans s y).trans (congrArg eRes h)
    · rintro ⟨t, ht, hteq⟩
      have hσD : σ ∈ B.val.decompositionSubgroup E₀ :=
        (hdecomp σ).mpr (hteq ▸ t.property)
      let s : B.val.decompositionSubgroup E₀ := ⟨σ, hσD⟩
      have hts : moveD s = t := Subtype.ext hteq.symm
      refine ⟨s, MonoidHom.mem_ker.mpr ?_, rfl⟩
      apply RingEquiv.ext
      intro y
      apply eRes.injective
      change eRes (s • y) = eRes y
      rw [← htrans s y, hts]
      exact DFunLike.congr_fun (MonoidHom.mem_ker.mp ht) (eRes y)
  · intro φ ψ hφ hψ
    let τ : A.val.decompositionSubgroup F := moveD ψ
    have hτ_inv : τ⁻¹ = moveD ψ⁻¹ := by
      apply Subtype.ext
      change (r * ι ψ.val * r⁻¹)⁻¹ = r * ι ψ.val⁻¹ * r⁻¹
      rw [map_inv]; group
    have hτ_act : ∀ z : ResidueField A.val, τ⁻¹ • z = z ^ (Nat.card v.residueField ^ d) := by
      intro z
      obtain ⟨y, rfl⟩ := eRes.surjective z
      rw [hτ_inv, htrans ψ⁻¹ y, hψ y, map_pow, hcard]
    refine ⟨τ * (φ ^ d)⁻¹, MonoidHom.mem_ker.mpr ?_, by
      change r * ι ψ.val * r⁻¹ * (φ.val ^ d)⁻¹ = _; rfl⟩
    apply RingEquiv.ext
    intro z
    change (τ * (φ ^ d)⁻¹) • z = z
    rw [mul_smul, pow_frob_action v A φ hφ d z, ← hτ_act z, smul_inv_smul]

/-! ### Step 6: Main theorem -/

private theorem places_at (fin : Finite v.residueField) (r : Absolute F)
    (u : GlobalFunctionFieldPlace k E) (hu : u = inducedPlace v A E r) :
    ∃ (B : Above u) (d : ℕ),
      (∀ x, x ∈ B.val ↔ r (sepEquiv E x) ∈ A.val) ∧
      Finite u.residueField ∧ 0 < d ∧
      Nat.card u.residueField = Nat.card v.residueField ^ d ∧
      (∀ σ, σ ∈ B.val.decompositionSubgroup E ↔
        r * embedGal E σ * r⁻¹ ∈ A.val.decompositionSubgroup F) ∧
      (∀ σ, σ ∈ inertia B.val ↔ r * embedGal E σ * r⁻¹ ∈ inertia A.val) ∧
      (∃ ψ, IsGeometricFrob u B ψ) ∧
      ∀ φ ψ, IsGeometricFrob v A φ → IsGeometricFrob u B ψ →
        r * embedGal E ψ.val * r⁻¹ * (φ.val ^ d)⁻¹ ∈ inertia A.val := by
  subst hu
  obtain ⟨d, hfin_u, hd_pos, hcard⟩ :=
    residueField_finite_and_card_abs v (inducedPlace v A E r) (inducedValSubring_over v A E r) fin
  obtain ⟨hdec, hin, hfrob⟩ := abstract_transport v A (inducedPlace v A E r) (inducedAbove v A E r)
    (sepEquiv E).toRingEquiv (embedGal E) r (embedGal_apply E) (mem_inducedAbove v A E r) d hcard
  exact ⟨inducedAbove v A E r, d, fun x => Iff.rfl, hfin_u, hd_pos, hcard,
    hdec, hin, exists_frob_of_finite (inducedPlace v A E r) (inducedAbove v A E r) hfin_u, hfrob⟩

theorem places (fin : Finite v.residueField) :
    ∃ (e : SeparableClosure E ≃ₐ[E] SeparableClosure F)
      (ι : Absolute E →* Absolute F) (w : Index v A E ≃ Fiber v E),
      Function.Injective ι ∧ ι.range = E.fixingSubgroup ∧
      (∀ σ x, ι σ (e x) = e (σ x)) ∧
      Finite (Fiber v E) ∧
      (∀ r x, x ∈ (w (cls v A E r)).val.valSubring ↔ r (x : E).val ∈ A.val) ∧
      ∀ r : Absolute F,
        let u := (w (cls v A E r)).val
        ∃ (B : Above u) (d : ℕ),
          (∀ x, x ∈ B.val ↔ r (e x) ∈ A.val) ∧
          Finite u.residueField ∧ 0 < d ∧
          Nat.card u.residueField = Nat.card v.residueField ^ d ∧
          (∀ σ, σ ∈ B.val.decompositionSubgroup E ↔
            r * ι σ * r⁻¹ ∈ A.val.decompositionSubgroup F) ∧
          (∀ σ, σ ∈ inertia B.val ↔ r * ι σ * r⁻¹ ∈ inertia A.val) ∧
          (∃ ψ, IsGeometricFrob u B ψ) ∧
          ∀ φ ψ, IsGeometricFrob v A φ → IsGeometricFrob u B ψ →
            r * ι ψ.val * r⁻¹ * (φ.val ^ d)⁻¹ ∈ inertia A.val := by
  have : Finite (Index v A E) := finite_index v A E
  refine ⟨sepEquiv E, embedGal E, doubleCosetEquiv v A E,
    embedGal_injective E, embedGal_range E, embedGal_apply E,
    Finite.of_equiv (Index v A E) (doubleCosetEquiv v A E),
    fun r x => Iff.rfl, ?_⟩
  intro r
  exact places_at v A E fin r (doubleCosetEquiv v A E (cls v A E r)).val rfl

end Liuxiv.PlaceDoubleCosets
end
