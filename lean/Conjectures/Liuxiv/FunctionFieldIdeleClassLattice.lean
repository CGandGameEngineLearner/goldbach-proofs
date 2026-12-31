import Conjectures.Liuxiv.FunctionFieldRiemannInequality
import Conjectures.Liuxiv.FunctionFieldDivisorFiniteness
import Conjectures.Liuxiv.FunctionFieldIdeleClassDegree

/-!
# Divisor classes, compact degree fibers and idele class lattices

Liu v2, Set-up 2.1(1),(7),(8), pp. 7 and 9.

A shift by one sufficiently large place makes every divisor of a fixed
degree equivalent to an effective divisor. Subtract the shift and use
finiteness for divisors bounded below. Lifting these representatives and
multiplying by integral units describes the entire degree fiber in the
idele class group. This argument needs no place of degree one.

The last result concerns a finite product of these class groups.
-/

noncomputable section
namespace Liuxiv.FunctionFieldIdeleClassLattice

open FunctionFieldIdeleTopology FunctionFieldIdeleDivisor FunctionFieldIdeleDegree
open FunctionFieldPoleGrowth FunctionFieldIdeleClassDegree FunctionFieldRiemannInequality
open FunctionFieldDivisorFiniteness PrincipalAdeleDiscreteness

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
variable (h : IsGlobalFunctionField k F)

/-- The subgroup of divisors coming from actual nonzero rational functions. -/
def principalDivisors (h : IsGlobalFunctionField k F) : AddSubgroup (GlobalFunctionFieldPlace k F →₀ ℤ) := by
  refine ⟨⟨⟨Set.range (principalDivisor h), ?_⟩, ⟨1, principal_one h⟩⟩, ?_⟩
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x * y, principal_mul h x y⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨x⁻¹, principal_inv h x⟩

/-- Representatives for all classes of a fixed degree, including negative degrees. -/
theorem finite_representatives (N : ℤ) :
    ∃ S : Set (GlobalFunctionFieldPlace k F →₀ ℤ), S.Finite ∧
      (∀ D ∈ S, weighted D = N) ∧
      ∀ D : GlobalFunctionFieldPlace k F →₀ ℤ, weighted D = N →
        ∃ x : Fˣ, D + principalDivisor h x ∈ S := by
  obtain ⟨v, hv⟩ := unbounded_degree h (riemannConstant h - N).toNat
  let B := Finsupp.single v (1 : ℤ)
  refine ⟨{D | -B ≤ D ∧ weighted D = N}, ?_, fun _ hd => hd.2, ?_⟩
  · exact (finite_bounded_below h (-B) N).subset fun _ hd => ⟨hd.1, hd.2.le⟩
  intro D hd
  have hb : riemannConstant h ≤ weighted (D + B) := by
    rw [map_add, hd, weighted_single, mul_one]
    omega
  obtain ⟨x, hx⟩ := effective_translate h (D + B) hb
  have he : weighted (principalDivisor h x) = 0 := weighted_principal h x
  refine ⟨x, ?_, by rw [map_add, he, add_zero, hd]⟩
  rw [add_right_comm] at hx
  exact neg_le_iff_add_nonneg.mpr hx

/-- The image of one degree fiber in the divisor class group is finite. -/
theorem finite_divisor_classes (N : ℤ) :
    (QuotientAddGroup.mk (s := principalDivisors h) ''
      {D : GlobalFunctionFieldPlace k F →₀ ℤ | weighted D = N}).Finite := by
  obtain ⟨S, hs, _, hr⟩ := finite_representatives h N
  refine (hs.image (QuotientAddGroup.mk (s := principalDivisors h))).subset ?_
  rintro _ ⟨D, hd, rfl⟩
  obtain ⟨x, hx⟩ := hr D hd
  refine ⟨_, hx, QuotientAddGroup.eq_iff_sub_mem.mpr ?_⟩
  rw [add_sub_cancel_left]
  exact ⟨x, rfl⟩

/-- The idele class group with its quotient topology. -/
abbrev IdeleClass := (FunctionFieldAdeleRing k F)ˣ ⧸ principalIdeles h

/-- Continuity of the integer-valued class degree. -/
theorem continuous_classDegree :
    Continuous (fun q : IdeleClass h => (classDegree h q).toAdd) :=
  ((classDegree_locallyConstant h).comp Multiplicative.toAdd).continuous

/-- The diagonal principal subgroup is closed. -/
theorem class_hausdorff : T2Space (IdeleClass h) := by
  have : IsClosed (principalIdeles h : Set (FunctionFieldAdeleRing k F)ˣ) :=
    principalIdeles_closed h
  infer_instance

/-- Compactness of every degree fiber, including an empty fiber. -/
theorem compact_fiber (N : ℤ) :
    IsCompact {q : IdeleClass h | (classDegree h q).toAdd = N} := by
  obtain ⟨S, hs, hn, hr⟩ := finite_representatives h N
  let f (D : GlobalFunctionFieldPlace k F →₀ ℤ) (u : (FunctionFieldAdeleRing k F)ˣ) :
      IdeleClass h := QuotientGroup.mk (u * lift h D)
  have hf (D : GlobalFunctionFieldPlace k F →₀ ℤ) : Continuous (f D) :=
    QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const)
  have he : {q : IdeleClass h | (classDegree h q).toAdd = N} =
      ⋃ D ∈ S, f D '' (integralUnits k F : Set (FunctionFieldAdeleRing k F)ˣ) := by
    ext q
    constructor
    · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
      intro ha
      have hd : degree h a = N := (classDegree_mk h a).symm.trans ha
      obtain ⟨x, hx⟩ := hr (divisor h a) hd
      let b := a * diagonalUnitsEmbedding h x
      have hb : divisor h b ∈ S := by
        unfold b
        rw [divisor_mul]
        exact hx
      refine Set.mem_iUnion₂.mpr ⟨divisor h b, hb, _, quotient_lift h b, ?_⟩
      unfold f
      rw [div_mul_cancel, QuotientGroup.eq_iff_div_mem]
      exact ⟨x, (mul_div_cancel_left a (diagonalUnitsEmbedding h x)).symm⟩
    · intro hq
      obtain ⟨D, hd, u, hu, rfl⟩ := Set.mem_iUnion₂.mp hq
      change (classDegree h (QuotientGroup.mk' (principalIdeles h) (u * lift h D))).toAdd = N
      rw [classDegree_mk, degree_mul, degree_integral h u hu, zero_add, degree_lift, hn D hd]
  rw [he]
  exact hs.isCompact_biUnion fun D _ => (integralUnits_compact k F h).image (hf D)

/-- Compactness of the degree-zero subgroup with its induced topology. -/
theorem compact_degree_zero : CompactSpace (classDegree h).ker := by
  apply isCompact_iff_compactSpace.mp
  exact compact_fiber h 0

/-- Evaluation on integer powers in the idele class group. -/
theorem classDegree_zpow (a : IdeleClass h) (n : ℤ) :
    (classDegree h (a ^ n)).toAdd = n * (classDegree h a).toAdd := by
  rw [map_zpow, toAdd_zpow, zsmul_eq_mul, Int.cast_id]

/-- Nonzero degree isolates the identity among the powers. -/
theorem discrete_powers (a : IdeleClass h) (ha : (classDegree h a).toAdd ≠ 0) :
    DiscreteTopology (Subgroup.zpowers a) := by
  apply discreteTopology_of_isOpen_singleton_one
  let f : Subgroup.zpowers a → ℤ := fun x => (classDegree h x.val).toAdd
  have hf : Continuous f := (continuous_classDegree h).comp continuous_subtype_val
  have he : ({1} : Set (Subgroup.zpowers a)) = f ⁻¹' {0} := by
    ext x
    change x = 1 ↔ (classDegree h x.val).toAdd = 0
    constructor
    · rintro rfl
      change (classDegree h 1).toAdd = 0
      rw [map_one]
      rfl
    · obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp x.property
      rw [← hn, classDegree_zpow]
      intro hz
      have h0 := (mul_eq_zero.mp hz).resolve_right ha
      apply Subtype.ext
      rw [← hn, h0, zpow_zero]
      rfl
  rw [he]
  exact (isOpen_discrete _).preimage hf

/-- A compact set of representatives for reduction by a positive-degree class. -/
theorem compact_strip (a : IdeleClass h) (ha : 0 < (classDegree h a).toAdd) :
    ∃ C : Set (IdeleClass h), IsCompact C ∧
      ∀ x : IdeleClass h, ∃ y ∈ C, x⁻¹ * y ∈ Subgroup.zpowers a := by
  let d := (classDegree h a).toAdd
  let C := ⋃ n ∈ Set.Ico (0 : ℤ) d, {q : IdeleClass h | (classDegree h q).toAdd = n}
  have hc : IsCompact C := (Set.finite_Ico (0 : ℤ) d).isCompact_biUnion
    (fun n _ => compact_fiber h n)
  refine ⟨C, hc, fun x => ?_⟩
  let z := (classDegree h x).toAdd
  refine ⟨x / a ^ (z / d), ?_, ?_⟩
  · refine Set.mem_iUnion₂.mpr ⟨z % d,
      ⟨Int.emod_nonneg z ha.ne', Int.emod_lt_of_pos z ha⟩, ?_⟩
    change (classDegree h (x / a ^ (z / d))).toAdd = z % d
    rw [map_div, toAdd_div, classDegree_zpow, Int.emod_def, mul_comm (z / d)]
  · rw [div_eq_mul_inv, inv_mul_cancel_left]
    exact (Subgroup.zpowers a).inv_mem (Subgroup.zpow_mem_zpowers _ _)

/-- A positive-degree element generates a cocompact subgroup. -/
theorem compact_mod_powers (a : IdeleClass h) (ha : 0 < (classDegree h a).toAdd) :
    CompactSpace (IdeleClass h ⧸ Subgroup.zpowers a) := by
  obtain ⟨C, hc, hr⟩ := compact_strip h a ha
  let π : IdeleClass h → IdeleClass h ⧸ Subgroup.zpowers a := QuotientGroup.mk
  have he : π '' C = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y, hy, he⟩ := hr x
    exact ⟨y, hy, (QuotientGroup.eq.mpr he).symm⟩
  apply isCompact_univ_iff.mp
  rw [← he]
  exact hc.image QuotientGroup.continuous_mk

/-- A local uniformizer defines a lattice for every choice of the closed place. -/
theorem uniformizer_lattice (v : GlobalFunctionFieldPlace k F) :
    let a : IdeleClass h := QuotientGroup.mk (lift h (Finsupp.single v 1))
    (classDegree h a).toAdd = v.degree ∧ DiscreteTopology (Subgroup.zpowers a) ∧
      CompactSpace (IdeleClass h ⧸ Subgroup.zpowers a) := by
  intro a
  have he : (classDegree h a).toAdd = v.degree := degree_uniformizer h v
  have hp : 0 < (classDegree h a).toAdd := by
    rw [he]
    exact Int.natCast_pos.mpr (degree_pos v h)
  exact ⟨he, discrete_powers h a hp.ne', compact_mod_powers h a hp⟩

/-- The lattice required for the multiplicative group in Set-up 2.1(8). -/
theorem exists_lattice :
    ∃ L : Subgroup (IdeleClass h), DiscreteTopology L ∧ CompactSpace (IdeleClass h ⧸ L) := by
  obtain ⟨v, _⟩ := unbounded_degree h 0
  exact ⟨_, (uniformizer_lattice h v).2⟩

/-- For a finite product, positive-degree generators can be chosen independently. -/
theorem split_lattice {ι : Type*} [Finite ι] (a : ι → IdeleClass h)
    (ha : ∀ i, 0 < (classDegree h (a i)).toAdd) :
    let L := Subgroup.pi Set.univ (fun i => Subgroup.zpowers (a i))
    DiscreteTopology L ∧ CompactSpace ((ι → IdeleClass h) ⧸ L) := by
  intro L
  constructor
  · let f (i : ι) (x : L) : Subgroup.zpowers (a i) :=
      ⟨x.val i, (Subgroup.mem_pi Set.univ).mp x.property i (Set.mem_univ i)⟩
    have hf (i : ι) : Continuous (f i) :=
      ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
    have he : ({1} : Set L) = ⋂ i : ι, f i ⁻¹' {1} := by
      ext x
      rw [Set.mem_singleton_iff, Set.mem_iInter]
      constructor
      · rintro rfl i
        rfl
      · intro hx
        apply Subtype.ext
        funext i
        exact congrArg Subtype.val (show f i x = 1 from hx i)
    apply discreteTopology_of_isOpen_singleton_one
    rw [he]
    apply isOpen_iInter_of_finite
    intro i
    have := discrete_powers h (a i) (ha i).ne'
    exact (isOpen_discrete _).preimage (hf i)
  · choose C hc hr using fun i => compact_strip h (a i) (ha i)
    let π : (ι → IdeleClass h) → (ι → IdeleClass h) ⧸ L := QuotientGroup.mk
    have he : π '' Set.univ.pi C = Set.univ := by
      apply Set.eq_univ_of_forall
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      choose y hy hy' using fun i => hr i (x i)
      refine ⟨y, fun i _ => hy i, (QuotientGroup.eq.mpr ?_).symm⟩
      exact (Subgroup.mem_pi Set.univ).mpr fun i _ => hy' i
    apply isCompact_univ_iff.mp
    rw [← he]
    exact (isCompact_univ_pi hc).image QuotientGroup.continuous_mk

end Liuxiv.FunctionFieldIdeleClassLattice
end
