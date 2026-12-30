import Conjectures.Liuxiv.FunctionFieldIdeleTopology

/-!
# Principal adeles, ideles and bounded rational functions

Liu, 2612.0205v2, Setting 2.1(1), (7)–(8), pp. 7, 9.
Use the full constant field to separate rational points in the restricted product.
-/

noncomputable section
namespace Liuxiv.PrincipalAdeleDiscreteness
open FunctionFieldIdeleTopology

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]

theorem exists_pole (h : IsGlobalFunctionField k F) (x : F)
    (hx : x ∉ Set.range (algebraMap k F)) :
    ∃ v : GlobalFunctionFieldPlace k F, x ∉ v.valSubring := by
  let R : Subalgebra k F := ⊥
  have hR : IsIntegrallyClosedIn R F := by
    refine isIntegrallyClosedIn_iff.mpr ⟨Subtype.val_injective, ?_⟩
    intro y hy
    have hi : IsIntegral k y := isIntegral_trans y hy
    exact ⟨⟨y, h.2.2.2 y hi.isAlgebraic⟩, rfl⟩
  have hsub : IsIntegrallyClosedIn R.toSubring F := hR
  obtain ⟨V, hV, hxV⟩ :=
    Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := R.toSubring) (x := x) hx
  have hn : V ≠ ⊤ := by
    rintro rfl
    exact hxV trivial
  refine ⟨⟨V, hn, ⟨?_⟩⟩, hxV⟩
  intro a ha
  let f := (algebraMap k F).codRestrict V (fun b => hV (R.algebraMap_mem b))
  exact (V.valuation_eq_one_iff (f a)).mp ((isUnit_iff_ne_zero.mpr ha).map f)

theorem all_integral_iff (h : IsGlobalFunctionField k F) (x : F) :
    (∀ v : GlobalFunctionFieldPlace k F, x ∈ v.valSubring) ↔ x ∈ Set.range (algebraMap k F) := by
  constructor
  · intro hx
    by_contra hn
    obtain ⟨v, hv⟩ := exists_pole h x hn
    exact hv (hx v)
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
  change diagonalEmbedding h x.val ∈ _ ∧ diagonalEmbedding h x.inv ∈ _ ↔ _
  rw [principal_integral_iff, principal_integral_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, _⟩
    have hn : a ≠ 0 := by
      rintro rfl
      exact x.ne_zero (ha.symm.trans (map_zero _))
    exact ⟨Units.mk0 a hn, Units.ext ha⟩
  · rintro ⟨u, rfl⟩
    exact ⟨⟨u.val, rfl⟩, ⟨u.inv, rfl⟩⟩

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
    obtain ⟨c, rfl⟩ := (principal_integral_iff h y).mp hy
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨⟨algebraMap k F c, rfl⟩, (principal_integral_iff h _).mpr ⟨c, rfl⟩⟩

theorem integral_principalIdeles (h : IsGlobalFunctionField k F) :
    (principalIdeles h : Set (FunctionFieldAdeleRing k F)ˣ) ∩
      (integralUnits k F : Set (FunctionFieldAdeleRing k F)ˣ) =
        Set.range (fun a : kˣ => diagonalUnitsEmbedding h (constantUnits k F a)) := by
  ext x
  constructor
  · rintro ⟨⟨y, rfl⟩, hy⟩
    obtain ⟨c, rfl⟩ := (principal_unit_integral_iff h y).mp hy
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨⟨constantUnits k F c, rfl⟩, (principal_unit_integral_iff h _).mpr ⟨c, rfl⟩⟩

private theorem isolate {X : Type*} [TopologicalSpace X] [T1Space X]
    {S U : Set X} (hU : IsOpen U) (hf : (S ∩ U).Finite)
    (x : S) (hx : x.val ∈ U) : IsOpen ({x} : Set S) := by
  have ho := (hU.sdiff (hf.sdiff (t := {x.val})).isClosed).preimage
    (continuous_subtype_val (p := fun y => y ∈ S))
  convert ho using 1
  ext y
  simp [Subtype.val_inj]
  aesop

theorem principalAdeles_discrete (h : IsGlobalFunctionField k F) :
    DiscreteTopology (principalAdeles h) := by
  have : Finite k := h.1
  apply discreteTopology_of_isOpen_singleton_zero
  apply isolate (isOpen_range_integralAdelesHom k F)
  · rw [integral_principalAdeles h]
    exact Set.finite_range _
  · exact ⟨0, map_zero _⟩

theorem principalIdeles_discrete (h : IsGlobalFunctionField k F) :
    DiscreteTopology (principalIdeles h) := by
  have : Finite k := h.1
  apply discreteTopology_of_isOpen_singleton_one
  apply isolate (integralUnits_open k F)
  · rw [integral_principalIdeles h]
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
    (C ∩ (principalAdeles h : Set (FunctionFieldAdeleRing k F))).Finite := by
  have := principalAdeles_discrete h
  have he : Topology.IsClosedEmbedding (Subtype.val : principalAdeles h → _) :=
    Topology.IsClosedEmbedding.subtypeVal (principalAdeles_closed h)
  have hf := (he.isCompact_preimage hC).finite_of_discrete.image Subtype.val
  exact hf.subset (fun x hx => ⟨⟨x, hx.2⟩, hx.1, rfl⟩)

theorem finite_principalIdeles_in_compact (h : IsGlobalFunctionField k F)
    {C : Set (FunctionFieldAdeleRing k F)ˣ} (hC : IsCompact C) :
    (C ∩ (principalIdeles h : Set (FunctionFieldAdeleRing k F)ˣ)).Finite := by
  have := principalIdeles_discrete h
  have he : Topology.IsClosedEmbedding (Subtype.val : principalIdeles h → _) :=
    Topology.IsClosedEmbedding.subtypeVal (principalIdeles_closed h)
  have hf := (he.isCompact_preimage hC).finite_of_discrete.image Subtype.val
  exact hf.subset (fun x hx => ⟨⟨x, hx.2⟩, hx.1, rfl⟩)

theorem finite_diagonal_preimage (h : IsGlobalFunctionField k F)
    {C : Set (FunctionFieldAdeleRing k F)} (hC : IsCompact C) :
    (diagonalEmbedding h ⁻¹' C).Finite := by
  have hf := (finite_principalAdeles_in_compact h hC).preimage
    (diagonalEmbedding_injective h).injOn
  exact hf.subset (fun x hx => ⟨hx, ⟨x, rfl⟩⟩)

theorem finite_diagonalUnits_preimage (h : IsGlobalFunctionField k F)
    {C : Set (FunctionFieldAdeleRing k F)ˣ} (hC : IsCompact C) :
    (diagonalUnitsEmbedding h ⁻¹' C).Finite := by
  have hf := (finite_principalIdeles_in_compact h hC).preimage
    (diagonalUnitsEmbedding_injective h).injOn
  exact hf.subset (fun x hx => ⟨hx, ⟨x, rfl⟩⟩)

theorem finite_meeting_translates (h : IsGlobalFunctionField k F)
    {C D : Set (FunctionFieldAdeleRing k F)ˣ} (hC : IsCompact C) (hD : IsCompact D) :
    {x : Fˣ | ∃ y ∈ C, diagonalUnitsEmbedding h x * y ∈ D}.Finite := by
  have hc := (hD.prod hC).image (continuous_fst.div' continuous_snd)
  apply (finite_diagonalUnits_preimage h hc).subset
  rintro x ⟨y, hy, hxy⟩
  exact ⟨(diagonalUnitsEmbedding h x * y, y), ⟨hxy, hy⟩, mul_div_cancel_right _ _⟩

theorem finite_meeting_add_translates (h : IsGlobalFunctionField k F)
    {C D : Set (FunctionFieldAdeleRing k F)} (hC : IsCompact C) (hD : IsCompact D) :
    {x : F | ∃ y ∈ C, diagonalEmbedding h x + y ∈ D}.Finite := by
  have hc := (hD.prod hC).image (continuous_fst.sub continuous_snd)
  apply (finite_diagonal_preimage h hc).subset
  rintro x ⟨y, hy, hxy⟩
  exact ⟨(diagonalEmbedding h x + y, y), ⟨hxy, hy⟩, add_sub_cancel_right _ _⟩

variable (h : IsGlobalFunctionField k F) (a b : (FunctionFieldAdeleRing k F)ˣ)

def boundedSpace (h : IsGlobalFunctionField k F) (a : (FunctionFieldAdeleRing k F)ˣ) : Submodule k F := by
  let S := (integralAdelesHom k F).range
  refine ⟨⟨⟨{x | a.val * diagonalEmbedding h x ∈ S}, ?_⟩, ?_⟩, ?_⟩
  · intro x y hx hy
    change a.val * diagonalEmbedding h (x + y) ∈ S
    rw [map_add, mul_add]
    exact S.add_mem hx hy
  · change a.val * diagonalEmbedding h 0 ∈ S
    rw [map_zero, mul_zero]
    exact S.zero_mem
  · intro c x hx
    change a.val * diagonalEmbedding h (c • x) ∈ S
    rw [Algebra.smul_def, map_mul, mul_left_comm]
    exact S.mul_mem ((principal_integral_iff h _).mpr ⟨c, rfl⟩) hx

theorem mem_boundedSpace (x : F) :
    x ∈ boundedSpace h a ↔ ∀ v : GlobalFunctionFieldPlace k F,
      a.val v * algebraMap F v.localField x ∈ v.localIntegers :=
  mem_range_integralAdelesHom k F (a.val * diagonalEmbedding h x)

theorem boundedSpace_finite : (boundedSpace h a : Set F).Finite := by
  have hc := (isCompact_range_integralAdelesHom h).image (show Continuous
    (fun z : FunctionFieldAdeleRing k F => a.inv * z) from continuous_const.mul continuous_id)
  apply (finite_diagonal_preimage h hc).subset
  intro x hx
  refine ⟨a.val * diagonalEmbedding h x, hx, ?_⟩
  exact a.inv_mul_cancel_left _

theorem boundedSpace_finiteDimensional : FiniteDimensional k (boundedSpace h a) := by
  have : Finite (boundedSpace h a) := (boundedSpace_finite h a).to_subtype
  exact Module.Finite.of_finite

theorem boundedSpace_one :
    boundedSpace h 1 = Submodule.span k {(1 : F)} := by
  ext x
  change (1 : FunctionFieldAdeleRing k F) * diagonalEmbedding h x ∈
    Set.range (integralAdelesHom k F) ↔ _
  rw [one_mul, principal_integral_iff, Submodule.mem_span_singleton]
  simp [Algebra.smul_def]

theorem boundedSpace_one_finrank : Module.finrank k (boundedSpace h 1) = 1 := by
  rw [boundedSpace_one]
  exact finrank_span_singleton one_ne_zero

theorem boundedSpace_mono (hab : (b / a).val ∈ Set.range (integralAdelesHom k F)) :
    boundedSpace h a ≤ boundedSpace h b := by
  intro x hx
  have hx' := (integralAdelesHom k F).range.mul_mem hab
    (show a.val * diagonalEmbedding h x ∈ (integralAdelesHom k F).range from hx)
  rw [← mul_assoc, ← Units.val_mul, div_mul_cancel] at hx'
  exact hx'

theorem boundedSpace_eq_of_unit (hab : b / a ∈ integralUnits k F) :
    boundedSpace h a = boundedSpace h b := by
  apply le_antisymm
  · exact boundedSpace_mono h a b ((mem_integralUnits k F _).mp hab).1
  · apply boundedSpace_mono
    rw [← inv_div]
    exact ((mem_integralUnits k F _).mp hab).2

theorem mem_principal_translate (c : Fˣ) (x : F) :
    x ∈ boundedSpace h (a * diagonalUnitsEmbedding h c) ↔
      c.val * x ∈ boundedSpace h a := by
  change a.val * diagonalEmbedding h c.val * diagonalEmbedding h x ∈
    (integralAdelesHom k F).range ↔
    a.val * diagonalEmbedding h (c.val * x) ∈ (integralAdelesHom k F).range
  rw [map_mul, mul_assoc]

def translateEquiv (h : IsGlobalFunctionField k F) (a : (FunctionFieldAdeleRing k F)ˣ) (c : Fˣ) :
    boundedSpace h (a * diagonalUnitsEmbedding h c) ≃ₗ[k] boundedSpace h a where
  toFun x := ⟨c.val * x.val, (mem_principal_translate h a c _).mp x.property⟩
  invFun y := ⟨(c⁻¹).val * y.val, (mem_principal_translate h a c _).mpr (by
    rw [c.mul_inv_cancel_left]
    exact y.property)⟩
  left_inv x := Subtype.ext (c.inv_mul_cancel_left _)
  right_inv y := Subtype.ext (c.mul_inv_cancel_left _)
  map_add' x y := Subtype.ext (mul_add _ _ _)
  map_smul' r x := Subtype.ext (mul_smul_comm _ _ _)

theorem finrank_principal_translate (c : Fˣ) :
    Module.finrank k (boundedSpace h (a * diagonalUnitsEmbedding h c)) =
      Module.finrank k (boundedSpace h a) :=
  (translateEquiv h a c).finrank_eq

theorem finrank_principal (c : Fˣ) :
    Module.finrank k (boundedSpace h (diagonalUnitsEmbedding h c)) = 1 := by
  have he := finrank_principal_translate h 1 c
  rw [one_mul, boundedSpace_one_finrank] at he
  exact he
end Liuxiv.PrincipalAdeleDiscreteness
end
