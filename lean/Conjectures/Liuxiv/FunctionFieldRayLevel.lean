import Conjectures.Liuxiv.FunctionFieldLevelDimension
import Conjectures.Liuxiv.FunctionFieldIdeleWeakApproximation

/-!
# Local units in a ray quotient of the idele class group

Liu, 2612.0205v1, p. 63, proof of Theorem 4.11. At the auxiliary
place the first principal units kill the ambiguity by constants.
-/

noncomputable section
namespace Liuxiv.FunctionFieldRayLevel
open FunctionFieldIdeleTopology FunctionFieldIdeleWeakApproximation
open FunctionFieldPicardGroup PrincipalAdeleDiscreteness
open FunctionFieldIdeleClassDegree GlobalFunctionFieldPlace
open CentralLatticeLevel FunctionFieldLevelDimension RestrictedProductLevelSplit
open FunctionFieldIdeleClassLattice
open scoped Classical

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
  (v w : GlobalFunctionFieldPlace k F)

open RestrictedProduct

theorem factor_continuous : Continuous (factor v) :=
  (RestrictedProduct.continuous_eval v).comp (ideleGroupEquiv_continuous k F)

theorem integral_iff (x : (FunctionFieldAdeleRing k F)ˣ) :
    x ∈ integralUnits k F ↔ ∀ i, factor i x ∈ localUnits i :=
  mem_fullLevel localUnits

theorem single_integral (x : v.localFieldˣ) (hx : x ∈ localUnits v) :
    single v x ∈ integralUnits k F := by
  rw [integral_iff]
  intro i
  by_cases he : i = v
  · subst i
    rwa [factor_single]
  rw [factor_ne v he]
  exact (localUnits i).one_mem

/-- The first principal units as a subgroup of the local multiplicative group. -/
def principalUnits : Subgroup v.localFieldˣ where
  carrier := {x | x ∈ localUnits v ∧ Valued.v (x.val - 1) < 1}
  one_mem' := ⟨(localUnits v).one_mem, by simp⟩
  mul_mem' := by
    intro a b ha hb
    refine ⟨(localUnits v).mul_mem ha.1 hb.1, ?_⟩
    change Valued.v (a.val * b.val - 1) < 1
    have hle : Valued.v a.val ≤ 1 := ha.1.1
    rw [show a.val * b.val - 1 = a.val * (b.val - 1) + (a.val - 1) by ring]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ha.2)
    rw [map_mul]
    exact (mul_le_of_le_one_left' hle).trans_lt hb.2
  inv_mem' := by
    intro a ha
    have hx := (localUnits v).inv_mem ha.1
    refine ⟨hx, ?_⟩
    have hle : Valued.v (a⁻¹).val ≤ 1 := hx.1
    rw [show (a⁻¹).val - 1 = (a⁻¹).val * (1 - a.val) by
      rw [mul_sub, mul_one, Units.inv_mul], map_mul, Valuation.map_sub_swap]
    exact (mul_le_of_le_one_left' hle).trans_lt ha.2

theorem mem_principalUnits (x : v.localFieldˣ) :
    x ∈ principalUnits v ↔ x ∈ localUnits v ∧ Valued.v (x.val - 1) < 1 := Iff.rfl

theorem principalUnits_open : IsOpen (principalUnits v : Set v.localFieldˣ) := by
  have h₁ := (Valued.isOpen_ball v.localField 1).preimage
    (Units.continuous_val.sub (continuous_const (y := (1 : v.localField))))
  change IsOpen ((localUnits v : Set v.localFieldˣ) ∩ {x | Valued.v (x.val - 1) < 1})
  apply (localUnits_open v).inter
  simpa only [Set.preimage_ofPred_eq, Pi.sub_apply, Valuation.restrict_lt_one_iff] using h₁

variable (U : Subgroup (localUnits v))

/-- The chosen kernel at v, first principal units at w, full units elsewhere. -/
def rayLevel : Subgroup (FunctionFieldAdeleRing k F)ˣ :=
  integralUnits k F ⊓ (U.map (localUnits v).subtype).comap (factor v) ⊓
    (principalUnits w).comap (factor w)

theorem mem_rayLevel (x : (FunctionFieldAdeleRing k F)ˣ) :
    x ∈ rayLevel v w U ↔ x ∈ integralUnits k F ∧
      factor v x ∈ U.map (localUnits v).subtype ∧ factor w x ∈ principalUnits w :=
  and_assoc

theorem rayLevel_le : rayLevel v w U ≤ integralUnits k F :=
  fun x hx => ((mem_rayLevel v w U x).mp hx).1

theorem rayLevel_open (ho : IsOpen (U : Set (localUnits v))) :
    IsOpen (rayLevel v w U : Set (FunctionFieldAdeleRing k F)ˣ) := by
  have hu : IsOpen (U.map (localUnits v).subtype : Set v.localFieldˣ) :=
    (localUnits_open v).isOpenMap_subtype_val _ ho
  exact ((integralUnits_open k F).inter (hu.preimage (factor_continuous v))).inter
    ((principalUnits_open w).preimage (factor_continuous w))

theorem at_place (hvw : w ≠ v) (u : localUnits v) :
    single v u.val ∈ rayLevel v w U ↔ u ∈ U := by
  rw [mem_rayLevel, factor_single, factor_ne v hvw]
  refine ⟨fun ha => ?_, fun hu => ⟨single_integral v _ u.property,
    Subgroup.mem_map_of_mem _ hu, (principalUnits w).one_mem⟩⟩
  obtain ⟨x, hx, he⟩ := ha.2.1
  exact (show x = u from Subtype.ext he) ▸ hx

theorem away {i : GlobalFunctionFieldPlace k F} (hiv : i ≠ v) (hiw : i ≠ w)
    (u : localUnits i) : single i u.val ∈ rayLevel v w U := by
  rw [mem_rayLevel, factor_ne i hiv.symm, factor_ne i hiw.symm]
  exact ⟨single_integral i _ u.property, (U.map (localUnits v).subtype).one_mem,
    (principalUnits w).one_mem⟩

theorem at_auxiliary (hvw : w ≠ v) (u : w.localFieldˣ) :
    single w u ∈ rayLevel v w U ↔ u ∈ principalUnits w := by
  rw [mem_rayLevel, factor_ne w hvw.symm, factor_single]
  exact ⟨fun h => h.2.2, fun hu => ⟨single_integral w _ hu.1,
    (U.map (localUnits v).subtype).one_mem, hu⟩⟩

variable [Algebra (RatFunc k) F] (h : IsGlobalFunctionField k F)

include h in
theorem rayLevel_compact (ho : IsOpen (U : Set (localUnits v))) :
    IsCompact (rayLevel v w U : Set (FunctionFieldAdeleRing k F)ˣ) :=
  (integralUnits_compact k F h).of_isClosed_subset
    ((rayLevel v w U).isClosed_of_isOpen (rayLevel_open v w U ho)) (rayLevel_le v w U)

theorem constant_congruent (c : kˣ)
    (hc : factor w (diagonalUnitsEmbedding h (constantUnits k F c)) ∈ principalUnits w) :
    c = 1 := by
  have hp := ((mem_principalUnits w _).mp hc).2
  change Valued.v (algebraMap F w.localField (algebraMap k F c.val) - 1) < 1 at hp
  rw [← map_one (algebraMap F w.localField), ← map_sub, valuation_algebraMap,
    ← map_one (algebraMap k F), ← map_sub] at hp
  by_contra hn
  have he : c.val - 1 ≠ 0 := sub_ne_zero.mpr (fun eq => hn (Units.ext eq))
  rw [valuation_algebraMap_eq_one w _ he] at hp
  exact lt_irrefl _ hp

theorem principal_trivial (x : (FunctionFieldAdeleRing k F)ˣ)
    (hp : x ∈ principalIdeles h) (hi : x ∈ integralUnits k F)
    (hw : factor w x ∈ principalUnits w) : x = 1 := by
  have hx : x ∈ (principalIdeles h : Set (FunctionFieldAdeleRing k F)ˣ) ∩
      (integralUnits k F : Set (FunctionFieldAdeleRing k F)ˣ) := ⟨hp, hi⟩
  rw [integral_principalIdeles h] at hx
  obtain ⟨c, rfl⟩ := hx
  simp only [constant_congruent w h c hw, map_one]

theorem principal_inter : principalIdeles h ⊓ rayLevel v w U = ⊥ := by
  apply bot_unique
  intro x hx
  exact Subgroup.mem_bot.mpr
    (principal_trivial w h x hx.1 (rayLevel_le v w U hx.2)
      (((mem_rayLevel v w U x).mp hx.2).2.2))

theorem unit_class_iff (hvw : w ≠ v) (u : localUnits v) :
    proj h (single v u.val) ∈ classLevel h (rayLevel v w U) ↔ u ∈ U := by
  refine ⟨?_, fun hu => Subgroup.mem_map_of_mem _ ((at_place v w U hvw u).mpr hu)⟩
  rintro ⟨y,hy,he⟩
  have hp : y⁻¹ * single v u.val ∈ principalIdeles h := QuotientGroup.eq.mp he
  have hi := (integralUnits k F).mul_mem
    ((integralUnits k F).inv_mem (rayLevel_le v w U hy)) (single_integral v _ u.property)
  have hw : factor w (y⁻¹ * single v u.val) ∈ principalUnits w := by
    rw [map_mul, map_inv, factor_ne v hvw, mul_one]
    exact (principalUnits w).inv_mem (((mem_rayLevel v w U y).mp hy).2.2)
  have heq := inv_mul_eq_one.mp (principal_trivial w h _ hp hi hw)
  exact (at_place v w U hvw u).mp (heq ▸ hy)

variable (a : IdeleClass h)

/-- The ray quotient used for an extension with a prescribed value on a degree lattice. -/
def modulus : Subgroup (IdeleClass h) :=
  Subgroup.zpowers a ⊔ classLevel h (rayLevel v w U)

private theorem class_normal (g : IsGlobalFunctionField k F) (L : Subgroup (IdeleClass g)) :
    L.Normal := by
  constructor
  intro x hx y
  rw [mul_comm y, mul_assoc, mul_inv_cancel, mul_one]
  exact hx

instance modulus_normal : (modulus v w U h a).Normal := class_normal h _

abbrev RayQuotient := IdeleClass h ⧸ modulus v w U h a

def reduce : IdeleClass h →* RayQuotient v w U h a :=
  QuotientGroup.mk' (modulus v w U h a)

theorem reduce_level {x : (FunctionFieldAdeleRing k F)ˣ} (hx : x ∈ rayLevel v w U) :
    reduce v w U h a (proj h x) = 1 := by
  rw [reduce, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  exact (show classLevel h (rayLevel v w U) ≤ modulus v w U h a from le_sup_right)
    (show proj h x ∈ classLevel h (rayLevel v w U) from
      Subgroup.mem_map_of_mem _ hx)

theorem reduce_generator : reduce v w U h a a = 1 := by
  rw [reduce, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  exact (show Subgroup.zpowers a ≤ modulus v w U h a from le_sup_left) (Subgroup.mem_zpowers a)

theorem modulus_open (ho : IsOpen (U : Set (localUnits v))) :
    IsOpen (modulus v w U h a : Set (IdeleClass h)) :=
  Subgroup.isOpen_mono (show classLevel h (rayLevel v w U) ≤ modulus v w U h a from le_sup_right)
    (class_level_topology h _ (rayLevel_open v w U ho) (rayLevel_compact v w U h ho)).1

theorem finite_ray (ho : IsOpen (U : Set (localUnits v))) (ha : (classDegree h a).toAdd ≠ 0) :
    Finite (RayQuotient v w U h a) := by
  have hg := class_level_topology h (rayLevel v w U)
    (rayLevel_open v w U ho) (rayLevel_compact v w U h ho)
  change Finite (IdeleClass h ⧸ (Subgroup.zpowers a ⊔ classLevel h (rayLevel v w U)))
  exact CentralLatticeLevel.finite_level (A := IdeleClass h) _ _ hg.1 hg.2 (compact_powers h a ha)

def unitMap : localUnits v →* RayQuotient v w U h a :=
  (((reduce v w U h a).comp (proj h)).comp (single v)).comp (localUnits v).subtype

theorem unitMap_ker (hvw : w ≠ v) (ha : (classDegree h a).toAdd ≠ 0) :
    (unitMap v w U h a).ker = U := by
  have hl : classLevel h (rayLevel v w U) ≤ (classDegree h).ker :=
    (Subgroup.map_mono (rayLevel_le v w U)).trans (integralClasses_le_kernel h)
  have : (classLevel h (rayLevel v w U)).Normal := class_normal h _
  have e : modulus v w U h a ⊓ (classDegree h).ker = classLevel h (rayLevel v w U) :=
    level_inter (A := IdeleClass h) (classDegree h) (classLevel h (rayLevel v w U)) a hl ha
  ext u
  change reduce v w U h a (proj h (single v u.val)) = 1 ↔ u ∈ U
  have hd : proj h (single v u.val) ∈ (classDegree h).ker :=
    integralClasses_le_kernel h (Subgroup.mem_map_of_mem _ (single_integral v _ u.property))
  rw [reduce, ← MonoidHom.mem_ker, QuotientGroup.ker_mk', ← unit_class_iff v w U h hvw,
    ← e, Subgroup.mem_inf, and_iff_left hd]

theorem ray_card (ha : (classDegree h a).toAdd ≠ 0) :
    (Nat.card k - 1) * (Nat.card (RayQuotient v w U h a) * (classDegree h).range.index) =
      (rayLevel v w U).relIndex (integralUnits k F) * Nat.card (picardDegree h).ker *
        (classDegree h a).toAdd.natAbs := by
  have hc := level_trivial_constants h _ (rayLevel_le v w U)
    (fun c hx => constant_congruent w h c (((mem_rayLevel v w U _).mp hx).2.2))
  have hd := level_card h _ a (class_level_le h _ (rayLevel_le v w U)) ha
  rw [← hc]
  exact (congrArg ((Nat.card k - 1) * ·) hd).trans (by ac_rfl)

private abbrev quotientCommGroup : CommGroup (RayQuotient v w U h a) where
  __ := (inferInstance : Group (RayQuotient v w U h a))
  mul_comm := by
    intro x y
    have hs : Function.Surjective (reduce v w U h a) := QuotientGroup.mk'_surjective _
    obtain ⟨x, rfl⟩ := hs x
    obtain ⟨y, rfl⟩ := hs y
    rw [← map_mul, ← map_mul, mul_comm x y]


variable {E : Type*} [Field E] [IsAlgClosed E] (χ : localUnits v →* Eˣ)

/-- Extend across the finite quotient without changing the prescribed local character. -/
theorem extension_at (hvw : w ≠ v) (ho : IsOpen (χ.ker : Set (localUnits v)))
    (ha : (classDegree h a).toAdd ≠ 0) :
    ∃ ξ : IdeleClass h →* Eˣ, IsLocallyConstant ξ ∧ (Set.range ξ).Finite ∧
      (∀ z, ξ z ^ Nat.card (RayQuotient v w χ.ker h a) = 1) ∧ ξ a = 1 ∧
      (∀ u : localUnits v, ξ (proj h (single v u.val)) = χ u) ∧
      (∀ x ∈ rayLevel v w χ.ker, ξ (proj h x) = 1) ∧ (χ = 1 → ξ = 1) := by
  by_cases he : χ = 1
  · subst χ
    refine ⟨1, IsLocallyConstant.one, ?_, ?_, rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
    · exact (Set.finite_singleton 1).subset (by rintro x ⟨y,rfl⟩; rfl)
    · intro z
      exact one_pow _
  let _ := quotientCommGroup v w χ.ker h a
  have : Finite (RayQuotient v w χ.ker h a) := finite_ray v w χ.ker h a ho ha
  have hd : DiscreteTopology (RayQuotient v w χ.ker h a) :=
    QuotientGroup.discreteTopology (modulus_open v w χ.ker h a ho)
  obtain ⟨ψ, hψ⟩ := (LatticeCharacterExtension.factor_iff (unitMap v w χ.ker h a) χ).mp
    (unitMap_ker v w χ.ker h a hvw ha).le
  refine ⟨ψ.comp (reduce v w χ.ker h a), ?_, ?_, ?_, ?_, fun u => (hψ u).symm, ?_, fun e => (he e).elim⟩
  · exact (IsLocallyConstant.of_discrete ψ).comp_continuous
      (show Continuous (reduce v w χ.ker h a) from QuotientGroup.continuous_mk)
  · apply (Set.finite_range ψ).subset
    rintro _ ⟨z,rfl⟩
    exact ⟨reduce v w χ.ker h a z, rfl⟩
  · intro z
    rw [MonoidHom.comp_apply, ← map_pow, pow_card_eq_one', map_one]
  · rw [MonoidHom.comp_apply, reduce_generator, map_one]
  · intro x hx
    rw [MonoidHom.comp_apply, reduce_level v w χ.ker h a hx, map_one]

/-- A finite order global twist with a single auxiliary place outside a given finite set. -/
theorem exists_extension (ho : IsOpen (χ.ker : Set (localUnits v)))
    (S : Finset (GlobalFunctionFieldPlace k F)) :
    ∃ w ≠ v, w ∉ S ∧ ∃ ξ : IdeleClass h →* Eˣ,
      IsLocallyConstant ξ ∧ (Set.range ξ).Finite ∧ (∃ n : ℕ, 0 < n ∧ ∀ z, ξ z ^ n = 1) ∧
      (∀ u : localUnits v, ξ (proj h (single v u.val)) = χ u) ∧
      (∀ u ∈ principalUnits w, ξ (proj h (single w u)) = 1) ∧
      (∀ i, i ≠ v → i ≠ w → ∀ u : localUnits i, ξ (proj h (single i u.val)) = 1) ∧
      (χ = 1 → ξ = 1) := by
  have : Infinite (GlobalFunctionFieldPlace k F) := FunctionFieldDivisorFiniteness.infinite_places h
  obtain ⟨w, hw⟩ := Finset.exists_notMem (insert v S)
  rw [Finset.mem_insert, not_or] at hw
  let a : IdeleClass h := QuotientGroup.mk (FunctionFieldIdeleDivisor.lift h (Finsupp.single v 1))
  have ha : (classDegree h a).toAdd ≠ 0 := by
    rw [show (classDegree h a).toAdd = v.degree from (uniformizer_lattice h v).1]
    exact_mod_cast (degree_pos v h).ne'
  obtain ⟨ξ, hl, hf, hn, _, hv, hu, ht⟩ := extension_at v w h a χ hw.1 ho ha
  have : Finite (RayQuotient v w χ.ker h a) := finite_ray v w χ.ker h a ho ha
  exact ⟨w, hw.1, hw.2, ξ, hl, hf, ⟨_, Nat.card_pos, hn⟩, hv,
    fun u hx => hu _ ((at_auxiliary v w χ.ker hw.1 u).mpr hx),
    fun _ hiv hiw u => hu _ (away v w χ.ker hiv hiw u), ht⟩

end Liuxiv.FunctionFieldRayLevel
end
