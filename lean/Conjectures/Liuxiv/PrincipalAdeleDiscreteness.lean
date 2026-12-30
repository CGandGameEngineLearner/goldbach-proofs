import Conjectures.Liuxiv.FunctionFieldIdeleTopology

/-!
# Principal adeles and ideles over a global function field

Liu, liuxiv:2612.0205v2, Set-up 2.1. All places are retained. The full
constant field controls the integral intersection of each diagonal subgroup.
-/

noncomputable section
namespace Liuxiv.PrincipalAdeleDiscreteness
open FunctionFieldIdeleTopology
variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]

theorem exists_pole (h : IsGlobalFunctionField k F) (x : F)
    (hx : x ∉ Set.range (algebraMap k F)) :
    ∃ v : GlobalFunctionFieldPlace k F, x ∉ v.valSubring := by
  have : Finite k := h.1
  have hx' : x ∉ (integralClosure k F).toSubring := fun hi =>
    hx (h.2.2.2 x ((mem_integralClosure_iff k F).mp hi).isAlgebraic)
  obtain ⟨V, _, hV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx'
  have hne : V ≠ ⊤ := fun he => hV (he.symm ▸ (show x ∈ (⊤ : ValuationSubring F) from trivial))
  exact ⟨⟨V, hne, by infer_instance⟩, hV⟩

theorem all_integral_iff (h : IsGlobalFunctionField k F) (x : F) :
    (∀ v : GlobalFunctionFieldPlace k F, x ∈ v.valSubring) ↔ x ∈ Set.range (algebraMap k F) := by
  constructor
  · intro hi
    by_contra hx
    obtain ⟨v, hv⟩ := exists_pole h x hx
    exact hv (hi v)
  · rintro ⟨a, rfl⟩ v
    exact v.valSubring.algebraMap_mem_of_isTrivialOn a

theorem principal_integral_iff (h : IsGlobalFunctionField k F) (x : F) :
    diagonalEmbedding h x ∈ Set.range (integralAdelesHom k F) ↔
      x ∈ Set.range (algebraMap k F) :=
  (diagonal_mem_range_iff h x).trans (all_integral_iff h x)

abbrev constantUnits (k F : Type*) [Field k] [Field F] [Algebra k F] : kˣ →* Fˣ :=
  Units.map (algebraMap k F).toMonoidHom

theorem principal_unit_integral_iff (h : IsGlobalFunctionField k F) (x : Fˣ) :
    diagonalUnitsEmbedding h x ∈ integralUnits k F ↔ x ∈ Set.range (constantUnits k F) := by
  rw [mem_integralUnits]
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := (principal_integral_iff h x.val).mp hx.1
    have hn : c ≠ 0 := fun he => x.ne_zero (hc.symm.trans (by rw [he, map_zero]))
    exact ⟨Units.mk0 c hn, Units.ext hc⟩
  · rintro ⟨c, rfl⟩
    exact ⟨(principal_integral_iff h _).mpr ⟨c.val, rfl⟩,
      (principal_integral_iff h _).mpr ⟨c.inv, rfl⟩⟩

def principalAdeles (h : IsGlobalFunctionField k F) : AddSubgroup (FunctionFieldAdeleRing k F) :=
  (diagonalEmbedding h).toAddMonoidHom.range

def principalIdeles (h : IsGlobalFunctionField k F) : Subgroup (FunctionFieldAdeleRing k F)ˣ :=
  (diagonalUnitsEmbedding h).range

theorem integral_principalAdeles (h : IsGlobalFunctionField k F) :
    (principalAdeles h : Set (FunctionFieldAdeleRing k F)) ∩ Set.range (integralAdelesHom k F) =
      Set.range (fun a : k => diagonalEmbedding h (algebraMap k F a)) := by
  ext x
  constructor
  · rintro ⟨⟨y, rfl⟩, hy⟩
    obtain ⟨a, rfl⟩ := (principal_integral_iff h y).mp hy
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨_, rfl⟩, (principal_integral_iff h _).mpr ⟨a, rfl⟩⟩

theorem integral_principalIdeles (h : IsGlobalFunctionField k F) :
    (principalIdeles h : Set (FunctionFieldAdeleRing k F)ˣ) ∩
      (integralUnits k F : Set (FunctionFieldAdeleRing k F)ˣ) =
        Set.range (fun a : kˣ => diagonalUnitsEmbedding h (constantUnits k F a)) := by
  ext x
  constructor
  · rintro ⟨⟨y, rfl⟩, hy⟩
    obtain ⟨a, rfl⟩ := (principal_unit_integral_iff h y).mp hy
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨_, rfl⟩, (principal_unit_integral_iff h _).mpr ⟨a, rfl⟩⟩

-- Delete the finitely many other points of an open neighbourhood.
private theorem isolate {X : Type*} [TopologicalSpace X] [T1Space X]
    {S U : Set X} (ho : IsOpen U) (hf : (S ∩ U).Finite) (x : S) (hx : x.val ∈ U) :
    IsOpen ({x} : Set S) := by
  have he : ({x} : Set S) = Subtype.val ⁻¹' (U \ ((S ∩ U) \ {x.val})) := by
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_sdiff, Set.mem_inter_iff]
    constructor
    · rintro rfl
      exact ⟨hx, fun h => h.2 rfl⟩
    · intro h
      exact Subtype.ext (by by_contra hn; exact h.2 ⟨⟨y.property, h.1⟩, hn⟩)
  rw [he]
  exact (ho.sdiff (hf.sdiff.isClosed)).preimage continuous_subtype_val

theorem principalAdeles_discrete (h : IsGlobalFunctionField k F) :
    DiscreteTopology (principalAdeles h) := by
  have : Finite k := h.1
  apply discreteTopology_of_isOpen_singleton_zero
  apply isolate (S := (principalAdeles h : Set (FunctionFieldAdeleRing k F)))
    (isOpen_range_integralAdelesHom k F)
  · rw [integral_principalAdeles]
    exact Set.finite_range _
  · exact ⟨0, map_zero _⟩

theorem principalIdeles_discrete (h : IsGlobalFunctionField k F) :
    DiscreteTopology (principalIdeles h) := by
  have : Finite k := h.1
  apply discreteTopology_of_isOpen_singleton_one
  apply isolate (S := (principalIdeles h : Set (FunctionFieldAdeleRing k F)ˣ))
    (integralUnits_open k F)
  · rw [integral_principalIdeles]
    exact Set.finite_range _
  · exact (integralUnits k F).one_mem

theorem principalAdeles_closed (h : IsGlobalFunctionField k F) :
    IsClosed (principalAdeles h : Set (FunctionFieldAdeleRing k F)) := by
  have := principalAdeles_discrete h
  exact AddSubgroup.isClosed_of_discreteTopology

theorem principalIdeles_closed (h : IsGlobalFunctionField k F) :
    IsClosed (principalIdeles h : Set (FunctionFieldAdeleRing k F)ˣ) := by
  have := principalIdeles_discrete h
  exact Subgroup.isClosed_of_discreteTopology

theorem finite_principalAdeles_in_compact (h : IsGlobalFunctionField k F)
    {C : Set (FunctionFieldAdeleRing k F)} (hC : IsCompact C) :
    (C ∩ (principalAdeles h : Set (FunctionFieldAdeleRing k F))).Finite :=
  (hC.inter_right (principalAdeles_closed h)).finite
    (IsDiscrete.mono (isDiscrete_iff_discreteTopology.mpr (principalAdeles_discrete h))
      Set.inter_subset_right)

theorem finite_principalIdeles_in_compact (h : IsGlobalFunctionField k F)
    {C : Set (FunctionFieldAdeleRing k F)ˣ} (hC : IsCompact C) :
    (C ∩ (principalIdeles h : Set (FunctionFieldAdeleRing k F)ˣ)).Finite :=
  (hC.inter_right (principalIdeles_closed h)).finite
    (IsDiscrete.mono (isDiscrete_iff_discreteTopology.mpr (principalIdeles_discrete h))
      Set.inter_subset_right)

theorem finite_diagonal_preimage (h : IsGlobalFunctionField k F)
    {C : Set (FunctionFieldAdeleRing k F)} (hC : IsCompact C) :
    (diagonalEmbedding h ⁻¹' C).Finite := by
  apply Set.Finite.of_finite_image _ (diagonalEmbedding_injective h).injOn
  apply (finite_principalAdeles_in_compact h hC).subset
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hx, ⟨x, rfl⟩⟩

theorem finite_diagonalUnits_preimage (h : IsGlobalFunctionField k F)
    {C : Set (FunctionFieldAdeleRing k F)ˣ} (hC : IsCompact C) :
    (diagonalUnitsEmbedding h ⁻¹' C).Finite := by
  apply Set.Finite.of_finite_image _ (diagonalUnitsEmbedding_injective h).injOn
  apply (finite_principalIdeles_in_compact h hC).subset
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hx, ⟨x, rfl⟩⟩

theorem finite_meeting_translates (h : IsGlobalFunctionField k F)
    {C D : Set (FunctionFieldAdeleRing k F)ˣ} (hC : IsCompact C) (hD : IsCompact D) :
    {x : Fˣ | ∃ y ∈ C, diagonalUnitsEmbedding h x * y ∈ D}.Finite := by
  apply (finite_diagonalUnits_preimage h ((hD.prod hC).image
    (continuous_fst.mul continuous_snd.inv))).subset
  rintro x ⟨y, hy, hxy⟩
  exact ⟨⟨_, y⟩, ⟨hxy, hy⟩, mul_inv_cancel_right _ _⟩

theorem finite_meeting_add_translates (h : IsGlobalFunctionField k F)
    {C D : Set (FunctionFieldAdeleRing k F)} (hC : IsCompact C) (hD : IsCompact D) :
    {x : F | ∃ y ∈ C, diagonalEmbedding h x + y ∈ D}.Finite := by
  apply (finite_diagonal_preimage h ((hD.prod hC).image
    (continuous_fst.sub continuous_snd))).subset
  rintro x ⟨y, hy, hxy⟩
  exact ⟨⟨_, y⟩, ⟨hxy, hy⟩, add_sub_cancel_right _ _⟩

variable (h : IsGlobalFunctionField k F) (a b : (FunctionFieldAdeleRing k F)ˣ)

def boundedSpace (h : IsGlobalFunctionField k F) (a : (FunctionFieldAdeleRing k F)ˣ) : Submodule k F where
  toAddSubmonoid := (integralAdelesHom k F).range.toAddSubmonoid.comap
    ((AddMonoidHom.mulLeft a.val).comp (diagonalEmbedding h).toAddMonoidHom)
  smul_mem' := by
    intro r x hx
    change a.val * diagonalEmbedding h (r • x) ∈ Set.range (integralAdelesHom k F)
    rw [Algebra.smul_def, map_mul, mul_left_comm a.val]
    exact (integralAdelesHom k F).range.mul_mem
      ((principal_integral_iff h _).mpr ⟨r, rfl⟩) hx

theorem mem_boundedSpace (x : F) :
    x ∈ boundedSpace h a ↔ ∀ v : GlobalFunctionFieldPlace k F,
      a.val v * algebraMap F v.localField x ∈ v.localIntegers :=
  mem_range_integralAdelesHom k F (a.val * diagonalEmbedding h x)

theorem boundedSpace_finite : (boundedSpace h a : Set F).Finite := by
  apply (finite_diagonal_preimage h ((isCompact_range_integralAdelesHom h).image
    (continuous_const.mul continuous_id : Continuous fun y => (a⁻¹).val * y))).subset
  intro x hx
  exact ⟨_, hx, a.inv_mul_cancel_left (diagonalEmbedding h x)⟩

theorem boundedSpace_finiteDimensional : FiniteDimensional k (boundedSpace h a) := by
  have : Finite (boundedSpace h a) := boundedSpace_finite h a
  exact Module.Finite.of_finite

theorem boundedSpace_one :
    boundedSpace h 1 = Submodule.span k {(1 : F)} := by
  ext x
  change (1 : FunctionFieldAdeleRing k F) * diagonalEmbedding h x ∈
    Set.range (integralAdelesHom k F) ↔ _
  rw [one_mul, principal_integral_iff, Submodule.mem_span_singleton]
  simp only [Set.mem_range, Algebra.smul_def, mul_one]

theorem boundedSpace_one_finrank : Module.finrank k (boundedSpace h 1) = 1 := by
  rw [boundedSpace_one]
  exact finrank_span_singleton one_ne_zero

theorem boundedSpace_mono (hab : (b / a).val ∈ Set.range (integralAdelesHom k F)) :
    boundedSpace h a ≤ boundedSpace h b := by
  intro x hx
  have he : (b / a).val * (a.val * diagonalEmbedding h x) = b.val * diagonalEmbedding h x := by
    rw [← mul_assoc, ← Units.val_mul, div_mul_cancel]
  change b.val * diagonalEmbedding h x ∈ Set.range (integralAdelesHom k F)
  rw [← he]
  exact (integralAdelesHom k F).range.mul_mem hab hx

theorem boundedSpace_eq_of_unit (hab : b / a ∈ integralUnits k F) :
    boundedSpace h a = boundedSpace h b := by
  refine le_antisymm (boundedSpace_mono h a b ((mem_integralUnits k F _).mp hab).1) ?_
  apply boundedSpace_mono
  rw [← inv_div]
  exact ((mem_integralUnits k F _).mp hab).2

theorem mem_principal_translate (c : Fˣ) (x : F) :
    x ∈ boundedSpace h (a * diagonalUnitsEmbedding h c) ↔
      c.val * x ∈ boundedSpace h a := by
  change (a.val * diagonalEmbedding h c.val) * diagonalEmbedding h x ∈
    Set.range (integralAdelesHom k F) ↔ a.val * diagonalEmbedding h (c.val * x) ∈
      Set.range (integralAdelesHom k F)
  rw [map_mul, mul_assoc]

def translateEquiv (h : IsGlobalFunctionField k F) (a : (FunctionFieldAdeleRing k F)ˣ) (c : Fˣ) :
    boundedSpace h (a * diagonalUnitsEmbedding h c) ≃ₗ[k] boundedSpace h a where
  toFun x := ⟨c.val * x.val, (mem_principal_translate h a c x.val).mp x.property⟩
  invFun y := ⟨(c⁻¹).val * y.val, (mem_principal_translate h a c _).mpr (by
    rw [c.mul_inv_cancel_left]; exact y.property)⟩
  left_inv x := Subtype.ext (c.inv_mul_cancel_left x.val)
  right_inv y := Subtype.ext (c.mul_inv_cancel_left y.val)
  map_add' x y := Subtype.ext (mul_add c.val x.val y.val)
  map_smul' r x := by
    apply Subtype.ext
    change c.val * (r • x.val) = r • (c.val * x.val)
    rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]

theorem finrank_principal_translate (c : Fˣ) :
    Module.finrank k (boundedSpace h (a * diagonalUnitsEmbedding h c)) =
      Module.finrank k (boundedSpace h a) :=
  (translateEquiv h a c).finrank_eq

theorem finrank_principal (c : Fˣ) :
    Module.finrank k (boundedSpace h (diagonalUnitsEmbedding h c)) = 1 := by
  have he := finrank_principal_translate h 1 c
  rw [one_mul] at he
  exact he.trans (boundedSpace_one_finrank h)

end Liuxiv.PrincipalAdeleDiscreteness
end
