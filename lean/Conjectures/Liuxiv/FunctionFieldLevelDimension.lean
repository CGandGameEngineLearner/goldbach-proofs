import Conjectures.Liuxiv.FunctionFieldPicardGroup
import Conjectures.Liuxiv.CentralLatticeLevel

/-!
# Class number formulas for the central lattice level

Liuxiv 2612.0205v1, p. 63, proof of Theorem 4.11. Count cosets in the
idele class group, keeping the index of the degree image explicit.
-/

noncomputable section
namespace Liuxiv.FunctionFieldLevelDimension
open FunctionFieldIdeleClassLattice FunctionFieldIdeleClassDegree FunctionFieldPicardGroup
open CentralLatticeLevel FunctionFieldRationalDivisors FunctionFieldIdeleTopology

theorem integer_index (b : Multiplicative ℤ) :
    (Subgroup.zpowers b).index = b.toAdd.natAbs := by
  let g := Multiplicative.ofAdd (1 : ℤ)
  have eq (x : Multiplicative ℤ) : g ^ x.toAdd = x := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow, zsmul_eq_mul]
    exact mul_one _
  have top : Subgroup.zpowers g = ⊤ :=
    top_unique fun x _ => Subgroup.mem_zpowers_iff.mpr ⟨x.toAdd, eq x⟩
  have ord : orderOf g = 0 := by
    have hz := congrArg Multiplicative.toAdd (pow_orderOf_eq_one g)
    rw [toAdd_pow, nsmul_eq_mul, toAdd_one] at hz
    change (orderOf g : ℤ) * 1 = 0 at hz
    rw [mul_one] at hz
    exact_mod_cast hz
  have h := Subgroup.index_zpowers_zpow top b.toAdd
  rwa [eq, ord, Nat.cast_zero, Int.gcd_zero_right] at h

section Abstract
variable {A : Type*} [Group A] (f : A →* Multiplicative ℤ)
  (K : Subgroup A) (a : A)

theorem map_level (hk : K ≤ f.ker) :
    (Subgroup.zpowers a ⊔ K).map f = Subgroup.zpowers (f a) := by
  rw [Subgroup.map_sup, MonoidHom.map_zpowers, (Subgroup.map_eq_bot_iff K).mpr hk, sup_bot_eq]

theorem level_inter [K.Normal] (hk : K ≤ f.ker) (ha : (f a).toAdd ≠ 0) :
    (Subgroup.zpowers a ⊔ K) ⊓ f.ker = K := by
  refine le_antisymm (fun x hx => ?_) (le_inf le_sup_right hk)
  obtain ⟨y, hy, z, hz, he⟩ := Subgroup.mem_sup_of_normal_right.mp hx.1
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  have hh : f x = 1 := hx.2
  rw [← he, map_mul, map_zpow, show f z = 1 from hk hz, mul_one] at hh
  have hn := congrArg Multiplicative.toAdd hh
  rw [toAdd_zpow, zsmul_eq_mul, Int.cast_id, toAdd_one] at hn
  rw [← he, (mul_eq_zero.mp hn).resolve_right ha, zpow_zero, one_mul]
  exact hz

theorem cyclic_index [K.Normal] [(Subgroup.zpowers a ⊔ K).Normal]
    (hk : K ≤ f.ker) (ha : (f a).toAdd ≠ 0) :
    (Subgroup.zpowers a ⊔ K).index * f.range.index =
      K.relIndex f.ker * (f a).toAdd.natAbs := by
  let H := Subgroup.zpowers a ⊔ K
  have he : K.relIndex f.ker = H.relIndex (H ⊔ f.ker) := by
    rw [Subgroup.relIndex_sup_left, ← Subgroup.inf_relIndex_right H, level_inter f K a hk ha]
  have hi := H.index_map f
  rw [map_level f K a hk, integer_index] at hi
  rw [he, hi, ← mul_assoc, Subgroup.relIndex_mul_index (show H ≤ H ⊔ f.ker from le_sup_left)]

end Abstract



open FunctionFieldIdeleDivisor

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  (h : IsGlobalFunctionField k F) (K : Subgroup (IdeleClass h)) (a : IdeleClass h)

private theorem normal_class (g : IsGlobalFunctionField k F) (L : Subgroup (IdeleClass g)) :
    L.Normal := by
  constructor
  intro x hx y
  rw [mul_comm y, mul_assoc, mul_inv_cancel, mul_one]
  exact hx

theorem compact_powers (ha : (classDegree h a).toAdd ≠ 0) :
    CompactSpace (IdeleClass h ⧸ Subgroup.zpowers a) := by
  rcases lt_or_gt_of_ne ha with hn | hp
  · rw [← Subgroup.zpowers_inv]
    exact compact_mod_powers h _ (by rw [map_inv, toAdd_inv]; exact neg_pos.mpr hn)
  exact compact_mod_powers h a hp

theorem degree_divides :
    (classDegree h).range.index ∣ (classDegree h a).toAdd.natAbs := by
  rw [← integer_index]
  exact Subgroup.index_dvd_of_le (Subgroup.zpowers_le.mpr ⟨a, rfl⟩)

theorem degree_index_pos :
    0 < (classDegree h).range.index := by
  have := FunctionFieldDivisorFiniteness.infinite_places h
  obtain ⟨v⟩ := (inferInstance : Nonempty (GlobalFunctionFieldPlace k F))
  have hd := degree_divides h (QuotientGroup.mk (lift h (Finsupp.single v 1)))
  rw [(uniformizer_lattice h v).1, Int.natAbs_natCast] at hd
  exact Nat.pos_of_dvd_of_pos hd (degree_pos v h)

theorem level_card (hk : K ≤ integralClasses h) (ha : (classDegree h a).toAdd ≠ 0) :
    Nat.card (IdeleClass h ⧸ (Subgroup.zpowers a ⊔ K)) * (classDegree h).range.index =
      K.relIndex (integralClasses h) * Nat.card (picardDegree h).ker *
        (classDegree h a).toAdd.natAbs := by
  rw [← Subgroup.index_eq_card, ← level_index h K hk]
  have : K.Normal := normal_class h K
  have : (Subgroup.zpowers a ⊔ K).Normal := normal_class h _
  exact cyclic_index (A := IdeleClass h) (classDegree h) K a (hk.trans (integralClasses_le_kernel h)) ha

variable (E : Type*) [Field E]

theorem dimension_times_index (ko : IsOpen (K : Set (IdeleClass h)))
    (kc : IsCompact (K : Set (IdeleClass h))) (ha : (classDegree h a).toAdd ≠ 0) :
    FiniteDimensional E (fixedFunctions K (Subgroup.zpowers a) E) ∧
    Module.finrank E (fixedFunctions K (Subgroup.zpowers a) E) * (classDegree h).range.index =
      K.relIndex (classDegree h).ker * (classDegree h a).toAdd.natAbs := by
  have hd := dimension (A := IdeleClass h) K (Subgroup.zpowers a) E ko kc (compact_powers h a ha)
  refine ⟨hd.1, ?_⟩
  rw [hd.2, ← Subgroup.index_eq_card]
  have : K.Normal := normal_class h K
  have : (Subgroup.zpowers a ⊔ K).Normal := normal_class h _
  exact cyclic_index (A := IdeleClass h) (classDegree h) K a (compact_le_kernel h K kc) ha

theorem dimension_at_level (ko : IsOpen (K : Set (IdeleClass h)))
    (hk : K ≤ integralClasses h) (ha : (classDegree h a).toAdd ≠ 0) :
    Module.finrank E (fixedFunctions K (Subgroup.zpowers a) E) =
      K.relIndex (integralClasses h) * Nat.card (picardDegree h).ker *
        ((classDegree h a).toAdd.natAbs / (classDegree h).range.index) := by
  have kc := (integralClasses_compact h).of_isClosed_subset (K.isClosed_of_isOpen ko) hk
  apply Nat.eq_of_mul_eq_mul_right (degree_index_pos h)
  rw [(dimension_times_index h K a E ko kc ha).2, level_index h K hk, mul_assoc
    (K.relIndex (integralClasses h) * _), Nat.div_mul_cancel (degree_divides h a)]

theorem dimension_integral (ha : (classDegree h a).toAdd ≠ 0) :
    Module.finrank E (fixedFunctions (integralClasses h) (Subgroup.zpowers a) E) =
      Nat.card (picardDegree h).ker *
        ((classDegree h a).toAdd.natAbs / (classDegree h).range.index) := by
  rw [dimension_at_level h _ a E (integralClasses_open h) le_rfl ha,
    Subgroup.relIndex_self, one_mul]



theorem class_level_le (U : Subgroup (FunctionFieldAdeleRing k F)ˣ)
    (hu : U ≤ integralUnits k F) : classLevel h U ≤ integralClasses h :=
  Subgroup.map_mono hu

theorem idele_level (U : Subgroup (FunctionFieldAdeleRing k F)ˣ)
    (ho : IsOpen (U : Set (FunctionFieldAdeleRing k F)ˣ))
    (hu : U ≤ integralUnits k F) (ha : (classDegree h a).toAdd ≠ 0) :
    Module.finrank E (fixedFunctions (classLevel h U) (Subgroup.zpowers a) E) =
      (classLevel h U).relIndex (integralClasses h) * Nat.card (picardDegree h).ker *
        ((classDegree h a).toAdd.natAbs / (classDegree h).range.index) :=
  dimension_at_level h _ a E (proj_open h _ ho) (class_level_le h U hu) ha

theorem uniformizer_dimension (v : GlobalFunctionFieldPlace k F) :
    let z : IdeleClass h := QuotientGroup.mk (lift h (Finsupp.single v 1))
    Module.finrank E (fixedFunctions (integralClasses h) (Subgroup.zpowers z) E) =
      Nat.card (picardDegree h).ker * (v.degree / (classDegree h).range.index) := by
  intro z
  have hd : (classDegree h z).toAdd = v.degree := (uniformizer_lattice h v).1
  have hv := Int.natCast_pos.mpr (degree_pos v h)
  rw [dimension_integral h _ E (by rw [hd]; exact hv.ne'), hd, Int.natAbs_natCast]

theorem degree_one_index (v : GlobalFunctionFieldPlace k F) (hv : v.degree = 1) :
    (classDegree h).range.index = 1 := by
  have hd := degree_divides h (QuotientGroup.mk (lift h (Finsupp.single v 1)))
  rw [(uniformizer_lattice h v).1, Int.natAbs_natCast, hv] at hd
  exact Nat.eq_one_of_dvd_one hd

theorem degree_one_dimension (v : GlobalFunctionFieldPlace k F) (hv : v.degree = 1) :
    let z : IdeleClass h := QuotientGroup.mk (lift h (Finsupp.single v 1))
    Module.finrank E (fixedFunctions (integralClasses h) (Subgroup.zpowers z) E) =
      Nat.card (picardDegree h).ker := by
  have hd := uniformizer_dimension h E v
  rw [degree_one_index h v hv, hv, Nat.div_one, mul_one] at hd
  exact hd

theorem ratFunc_dimension (k : Type*) [Field k] [Finite k]
    (x : IdeleClass (ratFunc_isGlobalFunctionField k inferInstance))
    (hx : (classDegree (ratFunc_isGlobalFunctionField k inferInstance) x).toAdd ≠ 0) :
    let H := ratFunc_isGlobalFunctionField k inferInstance
    Module.finrank E (fixedFunctions (classLevel H (integralUnits k (RatFunc k)))
      (Subgroup.zpowers x) E) = (classDegree H x).toAdd.natAbs := by
  intro H
  have eq : Nat.card (picardDegree H).ker = 1 :=
    (class_number_one_iff H).mpr (integralClasses_eq_kernel_of_constant_zero H (ratFunc_constant k))
  have top : (classDegree H).range = ⊤ := MonoidHom.range_eq_top.mpr (ratFunc_classDegree_surjective k)
  have he := dimension_integral H x E hx
  rw [eq, one_mul, top, Subgroup.index_top, Nat.div_one] at he
  exact he

theorem ratFunc_infty (k : Type*) [Field k] [Finite k] :
    let H := ratFunc_isGlobalFunctionField k inferInstance
    let z : IdeleClass H := QuotientGroup.mk (lift H (Finsupp.single (ratFuncInftyPlace k) 1))
    Module.finrank E (fixedFunctions (integralClasses H) (Subgroup.zpowers z) E) = 1 := by
  intro H z
  exact (degree_one_dimension H E _ (ratFuncInftyPlace_degree k)).trans
    ((class_number_one_iff H).mpr (integralClasses_eq_kernel_of_constant_zero H (ratFunc_constant k)))



section Correction
variable {A B : Type*} [CommGroup A] [Group B] (f : A →* B) (U V : Subgroup A)

theorem projected_index (hu : U ≤ V) :
    U.relIndex (f.ker ⊓ V) * (U.map f).relIndex (V.map f) = U.relIndex V := by
  rw [← Subgroup.relIndex_comap, Subgroup.comap_map_eq]
  have e := Subgroup.relIndex_inf_mul_relIndex U (U ⊔ f.ker) V
  rw [sup_inf_assoc_of_le f.ker hu, Subgroup.relIndex_sup_left,
    inf_eq_left.mpr (show U ≤ U ⊔ f.ker from le_sup_left)] at e
  exact e

end Correction

open PrincipalAdeleDiscreteness
variable (U : Subgroup (FunctionFieldAdeleRing k F)ˣ)

theorem level_constants (hu : U ≤ integralUnits k F) :
    (U.comap ((diagonalUnitsEmbedding h).comp (constantUnits k F))).index *
      (classLevel h U).relIndex (integralClasses h) = U.relIndex (integralUnits k F) := by
  have e := projected_index (proj h) U (integralUnits k F) hu
  have eq : (proj h).ker ⊓ integralUnits k F =
      ((diagonalUnitsEmbedding h).comp (constantUnits k F)).range := by
    rw [proj, QuotientGroup.ker_mk']
    exact SetLike.coe_injective (integral_principalIdeles h)
  rw [eq, ← Subgroup.index_comap] at e
  exact e

theorem level_trivial_constants (hu : U ≤ integralUnits k F)
    (hc : ∀ c : kˣ, diagonalUnitsEmbedding h (constantUnits k F c) ∈ U → c = 1) :
    (Nat.card k - 1) * (classLevel h U).relIndex (integralClasses h) =
      U.relIndex (integralUnits k F) := by
  have eq : U.comap ((diagonalUnitsEmbedding h).comp (constantUnits k F)) = ⊥ :=
    bot_unique fun c he => Subgroup.mem_bot.mpr (hc c he)
  have e := level_constants h U hu
  rwa [eq, Subgroup.index_bot, Nat.card_units] at e

theorem level_all_constants (hu : U ≤ integralUnits k F)
    (hc : ∀ c : kˣ, diagonalUnitsEmbedding h (constantUnits k F c) ∈ U) :
    (classLevel h U).relIndex (integralClasses h) = U.relIndex (integralUnits k F) := by
  have eq : U.comap ((diagonalUnitsEmbedding h).comp (constantUnits k F)) = ⊤ :=
    top_unique fun c _ => hc c
  have e := level_constants h U hu
  rwa [eq, Subgroup.index_top, one_mul] at e

theorem idele_dimension (ho : IsOpen (U : Set (FunctionFieldAdeleRing k F)ˣ))
    (hu : U ≤ integralUnits k F) (ha : (classDegree h a).toAdd ≠ 0) :
    (U.comap ((diagonalUnitsEmbedding h).comp (constantUnits k F))).index *
      Module.finrank E (fixedFunctions (classLevel h U) (Subgroup.zpowers a) E) =
    U.relIndex (integralUnits k F) * Nat.card (picardDegree h).ker *
      ((classDegree h a).toAdd.natAbs / (classDegree h).range.index) := by
  rw [idele_level h a E U ho hu ha, ← mul_assoc, ← mul_assoc, level_constants h U hu]

end Liuxiv.FunctionFieldLevelDimension
end
