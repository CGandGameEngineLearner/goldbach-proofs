import Conjectures.Liuxiv.FunctionFieldIdeleClassLattice
import Conjectures.Liuxiv.FunctionFieldRationalDivisors

/-!
# Picard groups and the compact subgroups of the idele class group

Jihao Liu, liuxiv:2612.0205v2, Set-up 2.1(1),(7),(8), pp. 7 and 9.
Use the actual principal divisors and the idele class topology. No
surjectivity of degree is required over a general function field.
-/

noncomputable section
namespace Liuxiv.FunctionFieldPicardGroup
open FunctionFieldIdeleClassLattice FunctionFieldIdeleTopology PrincipalAdeleDiscreteness

open FunctionFieldIdeleDegree FunctionFieldIdeleDivisor FunctionFieldPoleGrowth
open FunctionFieldIdeleClassDegree FunctionFieldRiemannRochBounds
open FunctionFieldRiemannInequality FunctionFieldDivisorFiniteness FunctionFieldRationalDivisors

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
variable (h : IsGlobalFunctionField k F)
variable (D E : GlobalFunctionFieldPlace k F →₀ ℤ)

theorem mem_principalDivisors :
    D ∈ principalDivisors h ↔ ∃ x : Fˣ, principalDivisor h x = D := Iff.rfl

abbrev DivisorClass := (GlobalFunctionFieldPlace k F →₀ ℤ) ⧸ principalDivisors h

def mk : (GlobalFunctionFieldPlace k F →₀ ℤ) →+ DivisorClass h :=
  QuotientAddGroup.mk' _

theorem mk_surjective : Function.Surjective (mk h) :=
  QuotientAddGroup.mk'_surjective _

theorem mk_zero_iff :
    mk h D = 0 ↔ ∃ x : Fˣ, principalDivisor h x = D :=
  (QuotientAddGroup.eq_zero_iff D).trans (mem_principalDivisors h D)

theorem mk_principal (x : Fˣ) : mk h (principalDivisor h x) = 0 :=
  (mk_zero_iff h _).mpr ⟨x, rfl⟩

theorem mk_eq_iff :
    mk h D = mk h E ↔ ∃ x : Fˣ, D = E + principalDivisor h x := by
  rw [← sub_eq_zero, ← map_sub, mk_zero_iff]
  exact exists_congr (fun x => by rw [eq_comm, sub_eq_iff_eq_add, add_comm])

theorem ell_eq (he : mk h D = mk h E) : ell h D = ell h E := by
  obtain ⟨x, rfl⟩ := (mk_eq_iff h D E).mp he
  exact ell_principal_translate h E x

theorem principal_le_weighted_ker : principalDivisors h ≤ weighted.ker := by
  intro A ha
  obtain ⟨x, rfl⟩ := (mem_principalDivisors h A).mp ha
  exact weighted_principal h x

def picardDegree : DivisorClass h →+ ℤ :=
  QuotientAddGroup.lift _ weighted (principal_le_weighted_ker h)

theorem picardDegree_mk : picardDegree h (mk h D) = weighted D := rfl

theorem picardDegree_range : (picardDegree h).range =
    (weighted (k := k) (F := F)).range := by
  ext n
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨B, rfl⟩ := mk_surjective h u
    exact ⟨B, rfl⟩
  · rintro ⟨B, rfl⟩
    exact ⟨mk h B, rfl⟩

theorem degree_zero_criterion (hd : weighted D = 0) :
    mk h D = 0 ↔ 0 < ell h D := by
  rw [mk_zero_iff, ell_pos_degree_zero_iff D h hd]
  exact exists_congr (fun _ => eq_comm)

theorem effective_iff :
    (∃ A, 0 ≤ A ∧ mk h A = mk h D) ↔ 0 < ell h D := by
  rw [ell_pos_iff]
  constructor
  · rintro ⟨A, ha, he⟩
    obtain ⟨x, rfl⟩ := (mk_eq_iff h A D).mp he
    exact ⟨x, ha⟩
  · rintro ⟨x, hx⟩
    exact ⟨_, hx, by rw [map_add, mk_principal, add_zero]⟩

theorem effective_of_constant_le (u : DivisorClass h) (hu : riemannConstant h ≤ picardDegree h u) :
    ∃ A, 0 ≤ A ∧ mk h A = u := by
  obtain ⟨A, rfl⟩ := mk_surjective h u
  exact (effective_iff h A).mpr ((ell_pos_iff h A).mpr (effective_translate h A hu))

theorem finite_fiber (n : ℤ) :
    {u : DivisorClass h | picardDegree h u = n}.Finite := by
  refine (finite_divisor_classes h n).subset ?_
  intro u hu
  obtain ⟨B, rfl⟩ := mk_surjective h u
  exact ⟨B, hu, rfl⟩

theorem finite_degree_zero : Finite (picardDegree h).ker :=
  (finite_fiber h 0).to_subtype

theorem finite_degrees {T : Set ℤ} (ht : T.Finite) :
    (picardDegree h ⁻¹' T).Finite := by
  refine (ht.biUnion fun n _ => finite_fiber h n).subset ?_
  intro u hu
  exact Set.mem_biUnion hu rfl

theorem fiber_card (u : DivisorClass h) :
    Nat.card {z : DivisorClass h // picardDegree h z = picardDegree h u} =
      Nat.card (picardDegree h).ker :=
  Nat.card_congr ((picardDegree h).fiberEquivKer u)

theorem picardDegree_injective_of_constant_zero (hg : riemannConstant h = 0) :
    Function.Injective (picardDegree h) := by
  intro u z hq
  obtain ⟨A, ha⟩ := mk_surjective h (u - z)
  have hn : weighted A = 0 := by
    rw [← picardDegree_mk h, ha, map_sub, hq, sub_self]
  rw [← sub_eq_zero, ← ha, degree_zero_criterion h _ hn]
  exact (ell_pos_iff h A).mpr (effective_translate h A (hg.trans hn.symm).le)

theorem ratFunc_picardDegree_bijective (k : Type*) [Field k] [Finite k] :
    Function.Bijective (picardDegree (ratFunc_isGlobalFunctionField k inferInstance)) := by
  let g := ratFunc_isGlobalFunctionField k inferInstance
  refine ⟨picardDegree_injective_of_constant_zero g (ratFunc_constant k), fun n => ?_⟩
  refine ⟨mk g (Finsupp.single (ratFuncInftyPlace k) n), ?_⟩
  rw [picardDegree_mk, weighted_single, ratFuncInftyPlace_degree, Nat.cast_one, one_mul]

def proj : (FunctionFieldAdeleRing k F)ˣ →* IdeleClass h :=
  QuotientGroup.mk' (principalIdeles h)

theorem proj_surjective : Function.Surjective (proj h) :=
  QuotientGroup.mk'_surjective _

theorem proj_continuous : Continuous (proj h) := QuotientGroup.continuous_mk

theorem proj_open : IsOpenMap (proj h) := QuotientGroup.isOpenMap_coe

theorem proj_principal (x : Fˣ) : proj h (diagonalUnitsEmbedding h x) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩

def integralClasses : Subgroup (IdeleClass h) :=
  (integralUnits k F).map (proj h)

theorem integralClasses_compact : IsCompact (integralClasses h : Set (IdeleClass h)) :=
  (integralUnits_compact k F h).image (proj_continuous h)

theorem integralClasses_open : IsOpen (integralClasses h : Set (IdeleClass h)) :=
  proj_open h _ (integralUnits_open k F)

def toPicard : IdeleClass h →* Multiplicative (DivisorClass h) :=
  QuotientGroup.lift (principalIdeles h)
    ((AddMonoidHom.toMultiplicative (mk h)).comp (divisorHom h)) (by
      rintro _ ⟨x, rfl⟩
      exact congrArg Multiplicative.ofAdd (mk_principal h x))

theorem toPicard_proj (a : (FunctionFieldAdeleRing k F)ˣ) :
    (toPicard h (proj h a)).toAdd = mk h (divisor h a) := rfl

theorem toPicard_surjective : Function.Surjective (toPicard h) := by
  intro u
  obtain ⟨D, hd⟩ := mk_surjective h u.toAdd
  refine ⟨proj h (lift h D), Multiplicative.toAdd.injective ?_⟩
  rw [toPicard_proj, divisor_lift, hd]

theorem toPicard_ker : (toPicard h).ker = integralClasses h := by
  ext u
  constructor
  · obtain ⟨a, rfl⟩ := proj_surjective h u
    intro ha
    have hz : mk h (divisor h a) = 0 :=
      congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp ha)
    obtain ⟨x, hx⟩ := (mk_zero_iff h _).mp hz
    refine ⟨a / diagonalUnitsEmbedding h x,
      (quotient_integral_iff h _ _).mpr hx.symm, ?_⟩
    rw [map_div, proj_principal, div_one]
  · rintro ⟨a, ha, rfl⟩
    apply MonoidHom.mem_ker.mpr
    apply Multiplicative.toAdd.injective
    rw [toPicard_proj, (divisor_eq_zero_iff h a).mpr ha, map_zero]
    rfl

theorem class_degree_eq (u : IdeleClass h) :
    (classDegree h u).toAdd = picardDegree h (toPicard h u).toAdd := by
  obtain ⟨a, rfl⟩ := proj_surjective h u
  rfl

def picardEquiv :
    (IdeleClass h ⧸ (toPicard h).ker) ≃* Multiplicative (DivisorClass h) :=
  QuotientGroup.quotientKerEquivOfSurjective (toPicard h) (toPicard_surjective h)

theorem picardEquiv_apply (u : IdeleClass h) :
    picardEquiv h (QuotientGroup.mk' (toPicard h).ker u) = toPicard h u := rfl

theorem picard_fiber (u : IdeleClass h) :
    {z : IdeleClass h | toPicard h z = toPicard h u} =
      (fun x => x * u) '' (integralClasses h : Set (IdeleClass h)) := by
  ext z
  constructor
  · intro he
    refine ⟨z / u, ?_, div_mul_cancel _ _⟩
    rw [← toPicard_ker]
    change toPicard h (z / u) = 1
    rw [map_div, div_eq_one]
    exact he
  · rintro ⟨x, hx, rfl⟩
    have hz : x ∈ (toPicard h).ker := by rw [toPicard_ker]; exact hx
    exact (map_mul (toPicard h) x u).trans (by rw [MonoidHom.mem_ker.mp hz, one_mul])

theorem picard_fiber_compact (D : DivisorClass h) :
    IsCompact {z : IdeleClass h | (toPicard h z).toAdd = D} := by
  obtain ⟨u, hu⟩ := toPicard_surjective h (Multiplicative.ofAdd D)
  have he : {z : IdeleClass h | (toPicard h z).toAdd = D} =
      {z : IdeleClass h | toPicard h z = toPicard h u} := by
    ext z
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hu]
    exact Multiplicative.toAdd.injective.eq_iff
  rw [he, picard_fiber]
  exact (integralClasses_compact h).image (continuous_mul_const u)

theorem compact_degrees {S : Set ℤ} (hs : S.Finite) :
    IsCompact {z : IdeleClass h | (classDegree h z).toAdd ∈ S} := by
  have he : {z : IdeleClass h | (classDegree h z).toAdd ∈ S} =
      ⋃ n ∈ S, {z : IdeleClass h | (classDegree h z).toAdd = n} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun hz => ⟨_, hz, rfl⟩, by rintro ⟨n, hn, rfl⟩; exact hn⟩
  rw [he]
  exact hs.isCompact_biUnion (fun n _ => compact_fiber h n)

theorem kernel_open : IsOpen ((classDegree h).ker : Set (IdeleClass h)) :=
  (classDegree_locallyConstant h).isOpen_fiber 1

theorem compact_le_kernel (L : Subgroup (IdeleClass h))
    (hl : IsCompact (L : Set (IdeleClass h))) : L ≤ (classDegree h).ker := by
  intro z hz
  let d : IdeleClass h → ℤ := fun u => (classDegree h u).toAdd
  have hc : Continuous d := continuous_classDegree h
  have hf := (hl.image hc).finite_of_discrete
  change d z = 0
  by_contra hn
  have hi : Function.Injective (fun n : ℤ => n * d z) :=
    fun _ _ e => mul_right_cancel₀ hn e
  apply Set.infinite_univ (α := ℤ)
  apply (hf.preimage hi.injOn).subset
  intro n _
  refine ⟨z ^ n, L.zpow_mem hz n, ?_⟩
  change (classDegree h (z ^ n)).toAdd = n * (classDegree h z).toAdd
  exact classDegree_zpow h z n

theorem compact_iff_le_kernel (L : Subgroup (IdeleClass h))
    (hl : IsClosed (L : Set (IdeleClass h))) :
    IsCompact (L : Set (IdeleClass h)) ↔ L ≤ (classDegree h).ker :=
  ⟨compact_le_kernel h L, fun he => (compact_fiber h 0).of_isClosed_subset hl he⟩

theorem compact_iff_closed_degree_image (S : Set (IdeleClass h)) :
    IsCompact S ↔ IsClosed S ∧ ((fun z => (classDegree h z).toAdd) '' S).Finite := by
  have := class_hausdorff h
  refine ⟨fun hs => ⟨hs.isClosed, (hs.image ?_).finite_of_discrete⟩, ?_⟩
  · exact continuous_classDegree h
  · rintro ⟨hc, hf⟩
    exact (compact_degrees h hf).of_isClosed_subset hc (fun z hz => ⟨z, hz, rfl⟩)

theorem integralClasses_le_kernel : integralClasses h ≤ (classDegree h).ker :=
  compact_le_kernel h _ (integralClasses_compact h)

theorem integralClasses_eq_kernel_of_constant_zero
    (hg : FunctionFieldRiemannInequality.riemannConstant h = 0) :
    integralClasses h = (classDegree h).ker := by
  refine le_antisymm (integralClasses_le_kernel h) ?_
  intro u hu
  rw [← toPicard_ker, MonoidHom.mem_ker]
  apply Multiplicative.toAdd.injective
  apply picardDegree_injective_of_constant_zero h hg
  rw [← class_degree_eq, MonoidHom.mem_ker.mp hu]
  exact (map_zero (picardDegree h)).symm

theorem finite_level (U : Subgroup (IdeleClass h))
    (hu : IsOpen (U : Set (IdeleClass h))) :
    Finite ((classDegree h).ker ⧸ U.subgroupOf (classDegree h).ker) := by
  have := compact_degree_zero h
  have ho : IsOpen (U.subgroupOf (classDegree h).ker : Set (classDegree h).ker) :=
    hu.preimage continuous_subtype_val
  have := QuotientGroup.discreteTopology ho
  exact finite_of_compact_of_discrete

theorem noncompact : ¬CompactSpace (IdeleClass h) := by
  intro hc
  obtain ⟨v, hv⟩ := FunctionFieldDivisorFiniteness.unbounded_degree h 0
  let u := proj h (lift h (Finsupp.single v 1))
  have hz : classDegree h u = 1 :=
    compact_le_kernel h ⊤ isCompact_univ (Subgroup.mem_top u)
  have he := degree_uniformizer h v
  change (classDegree h u).toAdd = (v.degree : ℤ) at he
  rw [hz] at he
  exact (Int.natCast_pos.mpr hv).ne he

def toPicardZero : (classDegree h).ker →* Multiplicative (picardDegree h).ker :=
  MonoidHom.mk' (fun z => Multiplicative.ofAdd
    (⟨(toPicard h z.val).toAdd, by
      change picardDegree h (toPicard h z.val).toAdd = 0
      rw [← class_degree_eq, MonoidHom.mem_ker.mp z.property]
      rfl⟩ : (picardDegree h).ker)) (by
        intro a b
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        change (toPicard h (a.val * b.val)).toAdd =
          (toPicard h a.val).toAdd + (toPicard h b.val).toAdd
        rw [map_mul]
        rfl)

theorem toPicardZero_apply (a : (classDegree h).ker) :
    (toPicardZero h a).toAdd.val = (toPicard h a.val).toAdd := rfl

theorem toPicardZero_surjective : Function.Surjective (toPicardZero h) := by
  intro u
  obtain ⟨z, hz⟩ := toPicard_surjective h (Multiplicative.ofAdd u.toAdd.val)
  have he : z ∈ (classDegree h).ker := by
    apply MonoidHom.mem_ker.mpr
    apply Multiplicative.toAdd.injective
    rw [class_degree_eq, hz]
    exact u.toAdd.property
  refine ⟨⟨z, he⟩, Multiplicative.toAdd.injective (Subtype.ext ?_)⟩
  exact congrArg Multiplicative.toAdd hz

theorem ker_toPicardZero :
    (toPicardZero h).ker = (integralClasses h).subgroupOf (classDegree h).ker := by
  rw [← toPicard_ker]
  ext z
  change toPicardZero h z = 1 ↔ toPicard h z.val = 1
  rw [← Multiplicative.toAdd.injective.eq_iff, ← Subtype.val_injective.eq_iff,
    toPicardZero_apply]
  exact Multiplicative.toAdd.injective.eq_iff

def picardZeroEquiv :
    ((classDegree h).ker ⧸ (toPicardZero h).ker) ≃*
      Multiplicative (picardDegree h).ker :=
  QuotientGroup.quotientKerEquivOfSurjective _ (toPicardZero_surjective h)

theorem picardZeroEquiv_apply (z : (classDegree h).ker) :
    picardZeroEquiv h (QuotientGroup.mk z) = toPicardZero h z := rfl

theorem integral_class_index :
    (integralClasses h).relIndex (classDegree h).ker = Nat.card (picardDegree h).ker := by
  change ((integralClasses h).subgroupOf (classDegree h).ker).index = _
  rw [← ker_toPicardZero, Subgroup.index_eq_card]
  exact Nat.card_congr (picardZeroEquiv h).toEquiv



theorem level_index (U : Subgroup (IdeleClass h)) (hu : U ≤ integralClasses h) :
    U.relIndex (classDegree h).ker =
      U.relIndex (integralClasses h) * Nat.card (picardDegree h).ker := by
  rw [← integral_class_index,
    Subgroup.relIndex_mul_relIndex U _ _ hu (integralClasses_le_kernel h)]

theorem class_number_one_iff :
    Nat.card (picardDegree h).ker = 1 ↔ integralClasses h = (classDegree h).ker := by
  rw [← integral_class_index, Subgroup.relIndex_eq_one]
  exact ⟨fun hle => le_antisymm (integralClasses_le_kernel h) hle,
    fun he => he.ge⟩

end Liuxiv.FunctionFieldPicardGroup
end
