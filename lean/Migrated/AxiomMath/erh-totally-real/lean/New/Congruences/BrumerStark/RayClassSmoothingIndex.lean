import Lib.ClassField.Global.RayClassGroup
import New.Congruences.BrumerStark.AbelianClassNumberMinus
import New.Congruences.FirstOrder.LayerClassDuality

/-!
# Brumer–Stark Node H5.4: Ray-Class Smoothing Exact Sequence & Odd-`ℓ` Minus-Part Cardinality

Formalises the ray-class smoothing exact sequence and odd-prime `ℓ`-part minus cardinality formula
for `New.IdeleRayClassGroup H ∅ T` (Dasgupta–Kakde, *Ann. of Math.* 197 (2023), Lemma 2.1 (22)–(23),
connecting `RayClassGroup.lean`, `ClassGroupMinusPart.lean`, `AbelianClassNumberMinus.lean`,
`DyadicSmoothness.lean`, and `LayerClassDuality.lean`).

## Main definitions and results

* **Part 1 — Exact ray-class smoothing sequence (any number field `K`, finite `T`):**
  - `New.BrumerStark.smoothIntUnits K T`: integral `T`-smooth units
    `{u : (𝓞 K)ˣ | ∀ w ∈ T, (u : 𝓞 K) - 1 ∈ w.asIdeal}`;
  - `New.BrumerStark.rayUnitReduction K T`: surjective homomorphism
    `New.idelesUnitOff (K := K) ∅ →* (w : T) → (New.ResField w.1)ˣ` with kernel
    `New.rayIdeleSubgroup K ∅ T`;
  - `New.BrumerStark.ideleRayToEmpty K T` & `New.BrumerStark.resUnitsToIdeleRay K T`: exact sequence
    `1 → (𝓞 K)ˣ / smoothIntUnits K T → ∏_{w ∈ T} (ResField w)ˣ → Cl^T(K) → Cl(K) → 1`;
  - `New.BrumerStark.card_ideleRayClassGroup_mul_unitIndex`: exact full ray class number formula
    `Nat.card (New.IdeleRayClassGroup K ∅ T) * (smoothIntUnits K T).index = NumberField.classNumber K * ∏ w ∈ hT.toFinset, (w.q - 1)`.
* **Part 2 — Odd-prime `ℓ`-primary plus/minus functor on finite commutative groups with involution:**
  - `New.BrumerStark.plusPPart ℓ c`, `New.BrumerStark.minusPPart ℓ c`;
  - `New.BrumerStark.pPrimarySubgroup_equiv_plus_prod_minus` &
    `New.BrumerStark.card_pPrimarySubgroup_eq_mul_plus_minus` for odd prime `ℓ ≠ 2`;
  - `New.BrumerStark.card_minusPPart_of_exact`: exact multiplicativity of `Nat.card (minusPPart ℓ ·)`
    on equivariant short exact sequences `1 → A → B → C → 1`.
* **Part 3 — CM unit quotient, residue-unit fiber, & exact odd-`ℓ` minus ray class cardinality:**
  - `New.BrumerStark.unitStarEquiv`, `New.BrumerStark.unitStarQuot`, `New.BrumerStark.resFieldStar`,
    `New.BrumerStark.resUnitsStar`, `New.BrumerStark.starIdeleRayEquiv`, and full equivariance;
  - `New.BrumerStark.card_minusPPart_unitQuot_eq_torsion`: for any CM field `H`, odd prime `ℓ ≠ 2`,
    and finite `star`-stable `T` with torsion-free `smoothIntUnits H T`,
    `Nat.card (minusPPart ℓ (unitStarQuot H T hT_star)) = ℓ ^ (NumberField.Units.torsionOrder H).factorization ℓ`;
  - `New.BrumerStark.card_minusPPart_resUnits_fiber`: for every `v : FinPlace (maximalRealSubfield H)`
    (split, inert, or ramified, in all residue characteristics including char 2),
    `Nat.card (minusPPart ℓ (resUnitsStar H {w | w.below H⁺ = v} _)) * ℓ ^ (v.q - 1).factorization ℓ = ∏ w | v, ℓ ^ (w.q - 1).factorization ℓ`;
  - `New.BrumerStark.card_minusPPart_ideleRayClassGroup_mul`: exact odd-`ℓ` minus-part ray-class
    smoothing formula (DK Lemma 2.1 (22)–(23)).
* **Part 4 — End-to-end smoothed analytic class number formula for odd-`ℓ` minus ray class groups:**
  - `New.BrumerStark.pow_factorization_smoothed_odd_L_zero_eq_card_minusPPart_ideleRayClassGroup`:
    cancels `w_H` and `∏_{w | T} (N w - 1) / ∏_{u | T} (N u - 1)` identically against
    `AbelianClassNumberMinus.smoothed_prod_odd_artinHeckeL_zero_mul_eq`.
* **Part 5 — Cyclotomic layer `H_b = layerField ℓ E b` specialisation & D1 / M6 / Pontryagin-dual bridges:**
  - `New.BrumerStark.twistIdeleAut_one_true_eq_star`,
    `New.BrumerStark.starRayClassAut_eq_starIdeleRayEquiv`,
    `New.BrumerStark.smoothIntUnits_layerField_torsionFree`,
    `New.BrumerStark.pow_factorization_smoothed_odd_L_zero_layerField_eq_card_minusPPart`;
  - `New.BrumerStark.card_minusPPart_brumerStark_eq_card_minusPPart_ideleRay`: equivariant
    `ℓ`-primary minus-part cardinality match to `New.BrumerStark.divisorsOff / principalDivisors`;
  - `New.BrumerStark.card_antiInvHom_quotSpan_eq_card_minusPPart` &
    `New.BrumerStark.card_layerCharsMinus_inertiaAwayFrom_eq_card_minusPPart`: exact Pontryagin-dual
    cardinality equality for `rayClassDualMinus` and Node D1 `layerCharsMinus (inertiaAwayFrom_star 𝔮)`.
-/

noncomputable section

open IsDedekindDomain NumberField Set Subgroup Units FiniteAdeleRing QuotientGroup
open scoped Classical Pointwise

namespace New.BrumerStark

/-! ## Part 1: Exact ray-class smoothing sequence for any number field `K` -/

section ExactSmoothingSequence

variable {K : Type*} [Field K] [NumberField K]

/-- Integral `T`-smooth units of `K`: units `u : (𝓞 K)ˣ` with `u ≡ 1 (mod w)` for all `w ∈ T`. -/
def smoothIntUnits (K : Type*) [Field K] [NumberField K] (T : Set (FinPlace K)) :
    Subgroup (𝓞 K)ˣ where
  carrier := {u | ∀ w ∈ T, (u : 𝓞 K) - 1 ∈ w.asIdeal}
  one_mem' := fun _ _ ↦ by simp
  mul_mem' {u v} hu hv w hw := by
    have heq : ((u * v : (𝓞 K)ˣ) : 𝓞 K) - 1 = (u : 𝓞 K) * ((v : 𝓞 K) - 1) + ((u : 𝓞 K) - 1) := by
      push_cast; ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hv w hw)) (hu w hw)
  inv_mem' {u} hu w hw := by
    have heq : ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) - 1 = -((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * ((u : 𝓞 K) - 1) := by
      rw [neg_mul, mul_sub, Units.inv_mul, mul_one]; ring
    rw [heq]
    exact Ideal.mul_mem_left _ _ (hu w hw)

@[simp]
lemma mem_smoothIntUnits {T : Set (FinPlace K)} {u : (𝓞 K)ˣ} :
    u ∈ smoothIntUnits K T ↔ ∀ w ∈ T, (u : 𝓞 K) - 1 ∈ w.asIdeal := Iff.rfl

/-- Inclusion of global integral units `(𝓞 K)ˣ` into everywhere-unit finite ideles
`New.idelesUnitOff ∅`. -/
def intUnitToIdele (K : Type*) [Field K] [NumberField K] :
    (𝓞 K)ˣ →* New.idelesUnitOff (K := K) ∅ where
  toFun u := ⟨New.principalIdele (Units.map (algebraMap (𝓞 K) K).toMonoidHom u), by
    rw [New.mem_idelesUnitOff]
    intro w _
    have h1 : Valued.v ((New.principalIdele (Units.map (algebraMap (𝓞 K) K).toMonoidHom u)).val w) =
        w.intValuation (u : 𝓞 K) := by
      change Valued.v (algebraMap K (New.LocField w) (algebraMap (𝓞 K) K (u : 𝓞 K))) = _
      rw [New.v_algebraMap_eq_valuation, HeightOneSpectrum.valuation_of_algebraMap]
    rw [h1]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 fun hmem ↦
      w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 <| by
        have h1' : ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * (u : 𝓞 K) = 1 := Units.inv_mul u
        rw [← h1']
        exact Ideal.mul_mem_left _ _ hmem)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' u v := Subtype.ext (by simp)

/-- A principal idele `principalIdele x` is everywhere a local unit iff `x` comes from a global
integral unit `u : (𝓞 K)ˣ`. -/
lemma principalIdele_mem_idelesUnitOff_empty_iff {x : Kˣ} :
    New.principalIdele x ∈ New.idelesUnitOff (K := K) ∅ ↔
      ∃ u : (𝓞 K)ˣ, x = Units.map (algebraMap (𝓞 K) K).toMonoidHom u := by
  constructor
  · intro hx
    obtain ⟨d, -, hd_ker, -, hd_prin⟩ := New.exists_idele_divisor_hom (K := K)
    have hd1 : d (New.principalIdele x) = 1 := hd_ker.ge hx
    rw [hd_prin] at hd1
    have hspan : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (x : K) = 1 := by
      simpa [toPrincipalIdeal] using congrArg Units.val hd1
    have hx_mem : (x : K) ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
      rw [← hspan]
      exact FractionalIdeal.mem_spanSingleton_self _ _
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff _).1 hx_mem
    have hspan_inv : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) ((x⁻¹ : Kˣ) : K) = 1 := by
      have hd1' : d (New.principalIdele x⁻¹) = 1 := by
        rw [map_inv, map_inv, hd_prin, hd1, inv_one]
      rw [hd_prin] at hd1'
      simpa [toPrincipalIdeal] using congrArg Units.val hd1'
    have hxinv_mem : ((x⁻¹ : Kˣ) : K) ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
      rw [← hspan_inv]
      exact FractionalIdeal.mem_spanSingleton_self _ _
    obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff _).1 hxinv_mem
    have hab : a * b = 1 := IsFractionRing.injective (𝓞 K) K (by rw [map_mul, ha, hb, map_one]; exact x.val_inv)
    have hba : b * a = 1 := by rw [mul_comm]; exact hab
    refine ⟨⟨a, b, hab, hba⟩, Units.ext ha.symm⟩
  · rintro ⟨u, rfl⟩
    exact (intUnitToIdele K u).2

/-- Reduction of an everywhere-unit finite idele `a ∈ idelesUnitOff ∅` to the product of local
residue-field unit groups `∏_{w ∈ T} (ResField w)ˣ`. -/
def rayUnitReduction (K : Type*) [Field K] [NumberField K] (T : Set (FinPlace K)) :
    New.idelesUnitOff (K := K) ∅ →* (w : T) → (New.ResField w.1)ˣ where
  toFun a w :=
    Units.map (New.reduceAt w.1).toMonoidHom
      ((Submonoid.unitsEquivUnitsType (New.Ô K).toSubmonoid)
        ⟨a.1, New.idelesUnitOff_empty.le a.2⟩)
  map_one' := funext fun _ ↦ map_one _
  map_mul' a b := funext fun w ↦ by
    change Units.map (New.reduceAt w.1).toMonoidHom
      ((Submonoid.unitsEquivUnitsType (New.Ô K).toSubmonoid)
        (⟨a.1, New.idelesUnitOff_empty.le a.2⟩ * ⟨b.1, New.idelesUnitOff_empty.le b.2⟩)) = _
    rw [map_mul, map_mul]
    rfl

lemma rayUnitReduction_val_apply {T : Set (FinPlace K)} (a : New.idelesUnitOff (K := K) ∅) (w : T) :
    ((rayUnitReduction K T a w : (New.ResField w.1)ˣ) : New.ResField w.1) =
      New.reduceAt w.1 ⟨a.1.val, New.mem_Ô.2 fun v ↦
        ((New.mem_idelesUnitOff.1 a.2) v (Set.notMem_empty v)).le⟩ := rfl

/-- Reduction of global integral units `(𝓞 K)ˣ` to `∏_{w ∈ T} (ResField w)ˣ`. -/
def globalUnitReduction (K : Type*) [Field K] [NumberField K] (T : Set (FinPlace K)) :
    (𝓞 K)ˣ →* (w : T) → (New.ResField w.1)ˣ :=
  (rayUnitReduction K T).comp (intUnitToIdele K)

lemma globalUnitReduction_apply (T : Set (FinPlace K)) (u : (𝓞 K)ˣ) (w : T) :
    globalUnitReduction K T u w =
      Units.map (algebraMap (𝓞 K) (New.ResField w.1)).toMonoidHom u := by
  apply Units.ext
  exact New.reduceAt_algebraMap w.1 (u : 𝓞 K)

lemma ker_globalUnitReduction (T : Set (FinPlace K)) :
    (globalUnitReduction K T).ker = smoothIntUnits K T := by
  ext u
  rw [MonoidHom.mem_ker, funext_iff, mem_smoothIntUnits]
  constructor
  · intro h w hw
    have hw1 := h ⟨w, hw⟩
    have hval : algebraMap (𝓞 K) (New.ResField w) (u : 𝓞 K) = 1 := by
      simpa [globalUnitReduction_apply] using congrArg Units.val hw1
    have h0 : algebraMap (𝓞 K) (New.ResField w) ((u : 𝓞 K) - 1) = 0 := by
      rw [map_sub, map_one, hval, sub_self]
    exact (New.algebraMap_ResField_eq_zero).1 h0
  · intro h ⟨w, hw⟩
    apply Units.ext
    rw [globalUnitReduction_apply]
    change algebraMap (𝓞 K) (New.ResField w) (u : 𝓞 K) = 1
    have h0 : algebraMap (𝓞 K) (New.ResField w) ((u : 𝓞 K) - 1) = 0 :=
      (New.algebraMap_ResField_eq_zero).2 (h w hw)
    rw [map_sub, map_one, sub_eq_zero] at h0
    exact h0

lemma mem_ker_rayUnitReduction_iff {T : Set (FinPlace K)} (a : New.idelesUnitOff (K := K) ∅) :
    a ∈ (rayUnitReduction K T).ker ↔ (a : (𝔸f K)ˣ) ∈ New.rayIdeleSubgroup K ∅ T := by
  rw [MonoidHom.mem_ker, funext_iff, New.mem_rayIdeleSubgroup]
  have ha_unit : ∀ w : FinPlace K, Valued.v (a.1.val w) = 1 :=
    fun w ↦ (New.mem_idelesUnitOff.1 a.2) w (Set.notMem_empty w)
  have ha_mem : a.1.val ∈ New.Ô K := New.mem_Ô.2 fun w ↦ (ha_unit w).le
  have h_iff (w : T) :
      rayUnitReduction K T a w = 1 ↔ Valued.v ((a.1.val w.1 : New.LocField w.1) - 1) < 1 := by
    rw [Units.ext_iff, Units.val_one, rayUnitReduction_val_apply]
    have h1 : New.reduceAt w.1 ⟨a.1.val, ha_mem⟩ = 1 ↔
        New.reduceAt w.1 (⟨a.1.val, ha_mem⟩ - 1) = 0 := by
      rw [map_sub, map_one, sub_eq_zero]
    rw [h1, New.reduceAt_eq_zero]
    rfl
  constructor
  · intro h
    refine ⟨fun w hw ↦ (h_iff ⟨w, hw⟩).1 (h ⟨w, hw⟩), fun w _ ↦ ha_unit w⟩
  · rintro ⟨h1, -⟩ ⟨w, hw⟩
    exact (h_iff ⟨w, hw⟩).2 (h1 w hw)

lemma rayUnitReduction_surjective {T : Set (FinPlace K)} (hT : T.Finite) :
    Function.Surjective (rayUnitReduction K T) := by
  intro f
  have h_lift (w : T) : ∃ u : (New.LocField w.1)ˣ, Valued.v (u : New.LocField w.1) = 1 ∧
      ∀ (hmem : (u : New.LocField w.1) ∈ New.LocInt w.1),
        IsLocalRing.residue (New.LocInt w.1) ⟨(u : New.LocField w.1), hmem⟩ = (f w : New.ResField w.1) := by
    obtain ⟨x, hx⟩ := New.reduceAt_surjective w.1 (f w : New.ResField w.1)
    have hlt : ¬ Valued.v (x.val w.1) < 1 := by
      intro hlt
      have h0 : New.reduceAt w.1 x = 0 := New.reduceAt_eq_zero.2 hlt
      exact (f w).ne_zero (hx.symm.trans h0)
    have hv : Valued.v (x.val w.1) = 1 := le_antisymm (New.mem_Ô.1 x.2 w.1) (le_of_not_gt hlt)
    have hne : x.val w.1 ≠ 0 := fun h0 ↦ by simp [h0] at hv
    refine ⟨Units.mk0 (x.val w.1) hne, hv, fun _ ↦ hx⟩
  choose u hu_val hu_res using h_lift
  let a : (𝔸f K)ˣ := ∏ w ∈ hT.toFinset,
    if hw : w ∈ T then New.locIdele w (u ⟨w, hw⟩) else 1
  have ha_mem : a ∈ New.idelesUnitOff (K := K) ∅ := by
    refine Subgroup.prod_mem _ fun w _ ↦ ?_
    split_ifs with hw
    · exact New.locIdele_mem_idelesUnitOff (hu_val ⟨w, hw⟩)
    · exact one_mem _
  refine ⟨⟨a, ha_mem⟩, funext fun w ↦ Units.ext ?_⟩
  rw [rayUnitReduction_val_apply]
  have haw : a.val w.1 = (u w : New.LocField w.1) := by
    have h1 : New.ideleAt w.1 a = u w := by
      dsimp only [a]
      rw [map_prod, Finset.prod_eq_single w.1]
      · simp [w.2]
      · intro v _ hvw
        split_ifs with hv
        · exact New.ideleAt_locIdele_of_ne hvw.symm _
        · exact map_one _
      · intro hnot
        exact absurd (hT.mem_toFinset.2 w.2) hnot
    exact congrArg Units.val h1
  have hmem_loc : (u w : New.LocField w.1) ∈ New.LocInt w.1 := by
    change Valued.v (u w : New.LocField w.1) ≤ 1
    exact (hu_val w).le
  change IsLocalRing.residue (New.LocInt w.1) ⟨a.val w.1, _⟩ = (f w : New.ResField w.1)
  have hsub : (⟨a.val w.1, (New.mem_Ô.1 ((Submonoid.mem_units_iff _ _).1
      (New.idelesUnitOff_empty.le ha_mem)).1) w.1⟩ : New.LocInt w.1) =
      ⟨(u w : New.LocField w.1), hmem_loc⟩ := Subtype.ext haw
  rw [hsub]
  exact hu_res w hmem_loc

/-- Canonical projection `Cl^T(K) →* Cl(K)` forgetting the `T`-smoothing condition. -/
def ideleRayToEmpty (K : Type*) [Field K] [NumberField K] (T : Set (FinPlace K)) :
    New.IdeleRayClassGroup K ∅ T →* New.IdeleRayClassGroup K ∅ ∅ :=
  QuotientGroup.map (New.principalIdele.range ⊔ New.rayIdeleSubgroup K ∅ T)
    (New.principalIdele.range ⊔ New.rayIdeleSubgroup K ∅ ∅) (MonoidHom.id _) (by
      refine sup_le le_sup_left (le_trans ?_ le_sup_right)
      intro a ha
      rw [New.rayIdeleSubgroup_empty_right, New.mem_idelesUnitOff]
      intro w _
      by_cases hw : w ∈ T
      · exact New.valued_eq_one_of_sub_one_lt_one (ha.1 w hw)
      · exact ha.2 w (by simp [hw]))

@[simp]
lemma ideleRayToEmpty_mk {T : Set (FinPlace K)} (a : (𝔸f K)ˣ) :
    ideleRayToEmpty K T (QuotientGroup.mk a) = QuotientGroup.mk a := rfl

lemma ideleRayToEmpty_surjective (T : Set (FinPlace K)) :
    Function.Surjective (ideleRayToEmpty K T) := by
  intro y
  induction y using QuotientGroup.induction_on with
  | H a => exact ⟨QuotientGroup.mk a, rfl⟩

/-- Canonical homomorphism `∏_{w ∈ T} (ResField w)ˣ →* Cl^T(K)` in the ray-class smoothing exact
sequence. -/
def resUnitsToIdeleRay (K : Type*) [Field K] [NumberField K] (T : Set (FinPlace K))
    (hT : T.Finite) :
    ((w : T) → (New.ResField w.1)ˣ) →* New.IdeleRayClassGroup K ∅ T :=
  (QuotientGroup.lift (rayUnitReduction K T).ker
    ((QuotientGroup.mk' (New.principalIdele.range ⊔ New.rayIdeleSubgroup K ∅ T)).comp
      (New.idelesUnitOff (K := K) ∅).subtype)
    (fun a ha ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact Subgroup.mem_sup_right ((mem_ker_rayUnitReduction_iff a).1 ha))).comp
    (QuotientGroup.quotientKerEquivOfSurjective (rayUnitReduction K T)
      (rayUnitReduction_surjective hT)).symm.toMonoidHom

@[simp]
lemma resUnitsToIdeleRay_rayUnitReduction {T : Set (FinPlace K)} (hT : T.Finite)
    (a : New.idelesUnitOff (K := K) ∅) :
    resUnitsToIdeleRay K T hT (rayUnitReduction K T a) = QuotientGroup.mk a.1 := by
  unfold resUnitsToIdeleRay
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have hq : (QuotientGroup.quotientKerEquivOfSurjective (rayUnitReduction K T)
      (rayUnitReduction_surjective hT)).symm (rayUnitReduction K T a) = QuotientGroup.mk a := by
    apply (QuotientGroup.quotientKerEquivOfSurjective (rayUnitReduction K T)
      (rayUnitReduction_surjective hT)).injective
    rw [MulEquiv.apply_symm_apply]
    rfl
  rw [hq]
  rfl

lemma range_resUnitsToIdeleRay {T : Set (FinPlace K)} (hT : T.Finite) :
    (resUnitsToIdeleRay K T hT).range = (ideleRayToEmpty K T).ker := by
  ext x
  induction x using QuotientGroup.induction_on with
  | H a =>
    rw [MonoidHom.mem_ker, ideleRayToEmpty_mk, QuotientGroup.eq_one_iff,
      New.rayIdeleSubgroup_empty_right, Subgroup.mem_sup]
    constructor
    · rintro ⟨f, hf⟩
      obtain ⟨u, rfl⟩ := rayUnitReduction_surjective hT f
      rw [resUnitsToIdeleRay_rayUnitReduction] at hf
      have hrel : u.1⁻¹ * a ∈ New.principalIdele.range ⊔ New.rayIdeleSubgroup K ∅ T :=
        (QuotientGroup.eq).1 hf
      obtain ⟨p, hp, r, hr, hpr⟩ := Subgroup.mem_sup.1 hrel
      have hr_unit : r ∈ New.idelesUnitOff (K := K) ∅ := by
        rw [New.mem_idelesUnitOff]
        intro w _
        by_cases hw : w ∈ T
        · exact New.valued_eq_one_of_sub_one_lt_one (hr.1 w hw)
        · exact hr.2 w (by simp [hw])
      refine ⟨p, hp, u.1 * r, mul_mem u.2 hr_unit, ?_⟩
      calc p * (u.1 * r) = u.1 * (p * r) := by rw [mul_left_comm]
        _ = u.1 * (u.1⁻¹ * a) := by rw [hpr]
        _ = a := mul_inv_cancel_left u.1 a
    · rintro ⟨p, hp, u, hu, rfl⟩
      refine ⟨rayUnitReduction K T ⟨u, hu⟩, ?_⟩
      rw [resUnitsToIdeleRay_rayUnitReduction]
      apply QuotientGroup.eq.2
      have h1 : u⁻¹ * (p * u) = p := by rw [mul_comm p u, _root_.inv_mul_cancel_left]
      rw [h1]
      exact Subgroup.mem_sup_left hp

lemma ker_resUnitsToIdeleRay {T : Set (FinPlace K)} (hT : T.Finite) :
    (resUnitsToIdeleRay K T hT).ker = (globalUnitReduction K T).range := by
  ext f
  obtain ⟨u, rfl⟩ := rayUnitReduction_surjective hT f
  rw [MonoidHom.mem_ker, resUnitsToIdeleRay_rayUnitReduction, QuotientGroup.eq_one_iff,
    Subgroup.mem_sup, MonoidHom.mem_range]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, r, hr, hxr⟩
    have hr_unit : r ∈ New.idelesUnitOff (K := K) ∅ := by
      rw [New.mem_idelesUnitOff]
      intro w _
      by_cases hw : w ∈ T
      · exact New.valued_eq_one_of_sub_one_lt_one (hr.1 w hw)
      · exact hr.2 w (by simp [hw])
    have hx_unit : New.principalIdele x ∈ New.idelesUnitOff (K := K) ∅ := by
      have h1 : New.principalIdele x = u.1 * r⁻¹ := by rw [← hxr, _root_.mul_inv_cancel_right]
      rw [h1]
      exact mul_mem u.2 (inv_mem hr_unit)
    obtain ⟨ε, rfl⟩ := principalIdele_mem_idelesUnitOff_empty_iff.1 hx_unit
    refine ⟨ε, ?_⟩
    have hr_ker : (⟨r, hr_unit⟩ : New.idelesUnitOff (K := K) ∅) ∈ (rayUnitReduction K T).ker :=
      (mem_ker_rayUnitReduction_iff ⟨r, hr_unit⟩).2 hr
    have hu_eq : u = intUnitToIdele K ε * ⟨r, hr_unit⟩ := Subtype.ext hxr.symm
    rw [hu_eq, map_mul, MonoidHom.mem_ker.1 hr_ker, mul_one]
    rfl
  · rintro ⟨ε, hε⟩
    have hdiff : (intUnitToIdele K ε)⁻¹ * u ∈ (rayUnitReduction K T).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv]
      change (globalUnitReduction K T ε)⁻¹ * rayUnitReduction K T u = 1
      rw [hε, inv_mul_cancel]
    have hr : ((intUnitToIdele K ε)⁻¹ * u : New.idelesUnitOff (K := K) ∅).1 ∈
        New.rayIdeleSubgroup K ∅ T := (mem_ker_rayUnitReduction_iff _).1 hdiff
    refine ⟨(intUnitToIdele K ε).1, ⟨Units.map (algebraMap (𝓞 K) K).toMonoidHom ε, rfl⟩,
      ((intUnitToIdele K ε)⁻¹ * u).1, hr, ?_⟩
    change (intUnitToIdele K ε).1 * ((intUnitToIdele K ε).1⁻¹ * u.1) = u.1
    rw [_root_.mul_inv_cancel_left]

/-- Exact finite cardinality of `∏_{w ∈ T} (ResField w)ˣ`. -/
lemma natCard_resUnits {T : Set (FinPlace K)} (hT : T.Finite) :
    Nat.card ((w : T) → (New.ResField w.1)ˣ) = ∏ w ∈ hT.toFinset, (w.q - 1) := by
  let _ : Fintype T := hT.fintype
  have h1 : ∀ w : T, Nat.card (New.ResField w.1)ˣ = w.1.q - 1 := fun w ↦ by
    have _ : Fintype (New.ResField w.1) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, New.card_ResField]
  rw [Nat.card_pi]
  simp_rw [h1]
  refine Finset.prod_bij (fun w _ ↦ w.1) (fun w _ ↦ hT.mem_toFinset.2 w.2)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ⟨⟨w, hT.mem_toFinset.1 hw⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Full ray-class smoothing cardinality formula (any number field `K`, finite `T`):**
`|Cl^T(K)| * [(𝓞 K)ˣ : 𝓞_{K,T}ˣ] = h_K * ∏_{w ∈ T} (N(w) - 1)`. -/
theorem card_ideleRayClassGroup_mul_unitIndex {T : Set (FinPlace K)} (hT : T.Finite) :
    Nat.card (New.IdeleRayClassGroup K ∅ T) * (smoothIntUnits K T).index =
      NumberField.classNumber K * ∏ w ∈ hT.toFinset, (w.q - 1) := by
  have _ : Finite T := hT.to_subtype
  have _ : Finite ((w : T) → (New.ResField w.1)ˣ) := Pi.finite
  have _ : Finite (New.IdeleRayClassGroup K ∅ T) := New.finite_ideleRayClassGroup hT
  have _ : Finite (New.IdeleRayClassGroup K ∅ ∅) := New.finite_ideleRayClassGroup Set.finite_empty
  have h1 : Nat.card (New.IdeleRayClassGroup K ∅ T) =
      NumberField.classNumber K * Nat.card (ideleRayToEmpty K T).ker := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (ideleRayToEmpty K T).ker
    have hq : Nat.card (New.IdeleRayClassGroup K ∅ T ⧸ (ideleRayToEmpty K T).ker) =
        NumberField.classNumber K := by
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective (ideleRayToEmpty K T)
        (ideleRayToEmpty_surjective T)).toEquiv,
        Nat.card_congr (New.ideleRayClassGroupEmptyEmptyEquivClassGroup (K := K)).toEquiv,
        Nat.card_eq_fintype_card]
      rfl
    rwa [hq] at hlag
  have h2 : Nat.card ((w : T) → (New.ResField w.1)ˣ) =
      Nat.card (ideleRayToEmpty K T).ker * Nat.card (globalUnitReduction K T).range := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (resUnitsToIdeleRay K T hT).ker
    have hq : Nat.card (((w : T) → (New.ResField w.1)ˣ) ⧸ (resUnitsToIdeleRay K T hT).ker) =
        Nat.card (ideleRayToEmpty K T).ker := by
      rw [← range_resUnitsToIdeleRay hT]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange (resUnitsToIdeleRay K T hT)).toEquiv
    rw [hq, ker_resUnitsToIdeleRay hT] at hlag
    exact hlag
  have h3 : (smoothIntUnits K T).index = Nat.card (globalUnitReduction K T).range := by
    rw [Subgroup.index, ← ker_globalUnitReduction T]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange (globalUnitReduction K T)).toEquiv
  rw [h1, h3, mul_assoc, ← h2, natCard_resUnits hT]

end ExactSmoothingSequence

/-! ## Part 2: Odd-prime `ℓ`-primary plus/minus functor on commutative groups with involution -/

section OddPrimaryPlusMinus

/-- The `ℓ`-primary plus subgroup `{x ∈ G[ℓ^∞] | c x = x}` of a commutative group with involution `c`. -/
def plusPPart {G : Type*} [CommGroup G] (ℓ : ℕ) (c : G ≃* G) : Subgroup G where
  carrier := {x | x ∈ pPrimarySubgroup G ℓ ∧ c x = x}
  one_mem' := ⟨(pPrimarySubgroup G ℓ).one_mem, map_one c⟩
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    exact ⟨(pPrimarySubgroup G ℓ).mul_mem ha1 hb1, by rw [map_mul, ha2, hb2]⟩
  inv_mem' := by
    rintro a ⟨ha1, ha2⟩
    exact ⟨(pPrimarySubgroup G ℓ).inv_mem ha1, by rw [map_inv, ha2]⟩

/-- The `ℓ`-primary minus subgroup `{x ∈ G[ℓ^∞] | c x = x⁻¹}` of a commutative group with
involution `c`. -/
def minusPPart {G : Type*} [CommGroup G] (ℓ : ℕ) (c : G ≃* G) : Subgroup G where
  carrier := {x | x ∈ pPrimarySubgroup G ℓ ∧ c x = x⁻¹}
  one_mem' := ⟨(pPrimarySubgroup G ℓ).one_mem, by simp⟩
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    exact ⟨(pPrimarySubgroup G ℓ).mul_mem ha1 hb1, by rw [map_mul, ha2, hb2, mul_inv_rev, mul_comm]⟩
  inv_mem' := by
    rintro a ⟨ha1, ha2⟩
    exact ⟨(pPrimarySubgroup G ℓ).inv_mem ha1, by rw [map_inv, ha2]⟩

@[simp]
lemma mem_plusPPart {G : Type*} [CommGroup G] {ℓ : ℕ} {c : G ≃* G} {x : G} :
    x ∈ plusPPart ℓ c ↔ x ∈ pPrimarySubgroup G ℓ ∧ c x = x := Iff.rfl

@[simp]
lemma mem_minusPPart {G : Type*} [CommGroup G] {ℓ : ℕ} {c : G ≃* G} {x : G} :
    x ∈ minusPPart ℓ c ↔ x ∈ pPrimarySubgroup G ℓ ∧ c x = x⁻¹ := Iff.rfl

private lemma odd_eq_one_of_sq_eq_one {G : Type*} [CommGroup G] {ℓ : ℕ}
    [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) {x : G} (hx : x ∈ pPrimarySubgroup G ℓ) (hsq : x ^ 2 = 1) :
    x = 1 := by
  obtain ⟨k, hk⟩ := hx
  have hcop : Nat.Coprime 2 (ℓ ^ k) :=
    ((Nat.prime_two.coprime_iff_not_dvd).2 fun hdvd ↦
      hℓ (((Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).1 hdvd).symm)).pow_right k
  have hdvd : orderOf x ∣ Nat.gcd 2 (ℓ ^ k) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hsq) (orderOf_dvd_of_pow_eq_one hk)
  rw [hcop.gcd_eq_one] at hdvd
  exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_one hdvd)

private lemma odd_exists_sq_eq {G : Type*} [CommGroup G] {ℓ : ℕ}
    [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) {x : G} (hx : x ∈ pPrimarySubgroup G ℓ) :
    ∃ y ∈ pPrimarySubgroup G ℓ, y ^ 2 = x ∧ ∀ g : G →* G, g x = x → g y = y := by
  obtain ⟨k, hk⟩ := hx
  have hcop : Nat.Coprime 2 (ℓ ^ k) :=
    ((Nat.prime_two.coprime_iff_not_dvd).2 fun hdvd ↦
      hℓ (((Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).1 hdvd).symm)).pow_right k
  let a : ℤ := Nat.gcdA 2 (ℓ ^ k)
  let b : ℤ := Nat.gcdB 2 (ℓ ^ k)
  have hbez : (1 : ℤ) = 2 * a + (ℓ ^ k : ℤ) * b := by
    have h := Nat.gcd_eq_gcd_ab 2 (ℓ ^ k)
    rw [hcop.gcd_eq_one] at h
    exact_mod_cast h
  have hy_mem : x ^ a ∈ pPrimarySubgroup G ℓ := ⟨k, by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hk, one_zpow]⟩
  have hsq : (x ^ a) ^ 2 = x := by
    have h2a : (2 : ℤ) * a = 1 - ((ℓ ^ k : ℕ) : ℤ) * b := by push_cast; linarith
    calc (x ^ a) ^ 2 = x ^ ((2 : ℤ) * a) := by rw [← zpow_natCast, ← zpow_mul, mul_comm]; rfl
      _ = x ^ (1 - ((ℓ ^ k : ℕ) : ℤ) * b) := by rw [h2a]
      _ = x ^ (1 : ℤ) * (x ^ (((ℓ ^ k : ℕ) : ℤ) * b))⁻¹ := by rw [zpow_sub]
      _ = x * ((x ^ (ℓ ^ k)) ^ b)⁻¹ := by rw [zpow_one, zpow_mul, zpow_natCast]
      _ = x := by rw [hk, one_zpow, inv_one, mul_one]
  refine ⟨x ^ a, hy_mem, hsq, fun g hg ↦ by rw [map_zpow, hg]⟩

/-- For any commutative group `G` with involution `c` and any odd prime `ℓ ≠ 2`, the `ℓ`-primary
subgroup splits canonically as `G[ℓ^∞]⁺ × G[ℓ^∞]⁻ ≃* G[ℓ^∞]`. -/
def pPrimarySubgroup_equiv_plus_prod_minus {G : Type*} [CommGroup G] (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : ℓ ≠ 2) (c : G ≃* G) (hc : ∀ x, c (c x) = x) :
    plusPPart ℓ c × minusPPart ℓ c ≃* pPrimarySubgroup G ℓ := by
  let f : plusPPart ℓ c × minusPPart ℓ c →* pPrimarySubgroup G ℓ :=
    { toFun := fun p ↦ ⟨p.1.1 * p.2.1, (pPrimarySubgroup G ℓ).mul_mem p.1.2.1 p.2.2.1⟩
      map_one' := Subtype.ext (mul_one 1)
      map_mul' := fun p q ↦ Subtype.ext (by
        change (p.1.1 * q.1.1) * (p.2.1 * q.2.1) = (p.1.1 * p.2.1) * (q.1.1 * q.2.1)
        ac_rfl) }
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hab
    have hmul : a * b = 1 := congrArg Subtype.val hab
    have hcmul : a * b⁻¹ = 1 := by
      have h := congrArg c hmul
      rw [map_mul, map_one, ha.2, hb.2] at h
      exact h
    have ha2 : a ^ 2 = 1 := by
      calc a ^ 2 = a * a := pow_two a
        _ = (a * b) * (a * b⁻¹) := by
          rw [mul_assoc, mul_left_comm b a b⁻¹, mul_inv_cancel, mul_one]
        _ = 1 * 1 := by rw [hmul, hcmul]
        _ = 1 := one_mul 1
    have ha1 : a = 1 := odd_eq_one_of_sq_eq_one hℓ ha.1 ha2
    have hb1 : b = 1 := by simpa [ha1] using hmul
    exact Prod.ext (Subtype.ext ha1) (Subtype.ext hb1)
  · rintro ⟨x, hx⟩
    have hcx : c x ∈ pPrimarySubgroup G ℓ := by
      obtain ⟨k, hk⟩ := hx
      exact ⟨k, by rw [← map_pow, hk, map_one]⟩
    have hp_mem : x * c x ∈ pPrimarySubgroup G ℓ := (pPrimarySubgroup G ℓ).mul_mem hx hcx
    have hm_mem : x * (c x)⁻¹ ∈ pPrimarySubgroup G ℓ :=
      (pPrimarySubgroup G ℓ).mul_mem hx ((pPrimarySubgroup G ℓ).inv_mem hcx)
    obtain ⟨a, ha_p, ha_sq, ha_fix⟩ := odd_exists_sq_eq hℓ hp_mem
    obtain ⟨b, hb_p, hb_sq, hb_fix⟩ := odd_exists_sq_eq hℓ hm_mem
    have ha_plus : a ∈ plusPPart ℓ c := ⟨ha_p, ha_fix c.toMonoidHom (by
      change c (x * c x) = x * c x; rw [map_mul, hc, mul_comm])⟩
    have hb_minus : b ∈ minusPPart ℓ c := ⟨hb_p, by
      have hinv := hb_fix (invMonoidHom.comp c.toMonoidHom) (by
        change (c (x * (c x)⁻¹))⁻¹ = x * (c x)⁻¹
        rw [map_mul, map_inv, hc, mul_inv_rev, inv_inv])
      exact inv_inj.1 (by simpa using hinv)⟩
    have hab_eq : a * b = x := by
      have hsq : (a * b * x⁻¹) ^ 2 = 1 := by
        rw [mul_pow, mul_pow, ha_sq, hb_sq, inv_pow, pow_two]
        calc (x * c x) * (x * (c x)⁻¹) * (x * x)⁻¹
            = (x * x) * (c x * (c x)⁻¹) * (x * x)⁻¹ := by ac_rfl
          _ = 1 := by rw [mul_inv_cancel, mul_one, mul_inv_cancel]
      have hmem : a * b * x⁻¹ ∈ pPrimarySubgroup G ℓ :=
        (pPrimarySubgroup G ℓ).mul_mem ((pPrimarySubgroup G ℓ).mul_mem ha_p hb_p)
          ((pPrimarySubgroup G ℓ).inv_mem hx)
      exact mul_inv_eq_one.1 (odd_eq_one_of_sq_eq_one hℓ hmem hsq)
    exact ⟨⟨⟨a, ha_plus⟩, ⟨b, hb_minus⟩⟩, Subtype.ext hab_eq⟩

/-- Exact cardinality splitting `|G[ℓ^∞]| = |G[ℓ^∞]⁺| * |G[ℓ^∞]⁻|` for odd prime `ℓ ≠ 2`. -/
theorem card_pPrimarySubgroup_eq_mul_plus_minus {G : Type*} [CommGroup G] [Finite G]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) (c : G ≃* G) (hc : ∀ x, c (c x) = x) :
    Nat.card (pPrimarySubgroup G ℓ) =
      Nat.card (plusPPart ℓ c) * Nat.card (minusPPart ℓ c) := by
  rw [← Nat.card_prod]
  exact (Nat.card_congr (pPrimarySubgroup_equiv_plus_prod_minus ℓ hℓ c hc).toEquiv).symm

/-- Equivariant isomorphisms preserve `Nat.card (minusPPart ℓ ·)`. -/
lemma card_minusPPart_congr {G₁ G₂ : Type*} [CommGroup G₁] [CommGroup G₂]
    (ℓ : ℕ) (c₁ : G₁ ≃* G₁) (c₂ : G₂ ≃* G₂) (e : G₁ ≃* G₂)
    (he : ∀ x, e (c₁ x) = c₂ (e x)) :
    Nat.card (minusPPart ℓ c₁) = Nat.card (minusPPart ℓ c₂) := by
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨e x.1, ⟨by obtain ⟨k, hk⟩ := x.2.1; exact ⟨k, by rw [← map_pow, hk, map_one]⟩,
        by rw [← he, x.2.2, map_inv]⟩⟩
      invFun := fun y ↦ ⟨e.symm y.1, ⟨by obtain ⟨k, hk⟩ := y.2.1; exact ⟨k, by rw [← map_pow, hk, map_one]⟩,
        by
          apply e.injective
          rw [he, e.apply_symm_apply, y.2.2, map_inv, e.apply_symm_apply]⟩⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }

/-- Equivariant isomorphisms preserve `Nat.card (plusPPart ℓ ·)`. -/
lemma card_plusPPart_congr {G₁ G₂ : Type*} [CommGroup G₁] [CommGroup G₂]
    (ℓ : ℕ) (c₁ : G₁ ≃* G₁) (c₂ : G₂ ≃* G₂) (e : G₁ ≃* G₂)
    (he : ∀ x, e (c₁ x) = c₂ (e x)) :
    Nat.card (plusPPart ℓ c₁) = Nat.card (plusPPart ℓ c₂) := by
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨e x.1, ⟨by obtain ⟨k, hk⟩ := x.2.1; exact ⟨k, by rw [← map_pow, hk, map_one]⟩,
        by rw [← he, x.2.2]⟩⟩
      invFun := fun y ↦ ⟨e.symm y.1, ⟨by obtain ⟨k, hk⟩ := y.2.1; exact ⟨k, by rw [← map_pow, hk, map_one]⟩,
        by
          apply e.injective
          rw [he, e.apply_symm_apply, y.2.2]⟩⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }

/-- Product multiplicativity of `minusPPart` on a finite product of commutative groups with
componentwise involutions. -/
lemma card_minusPPart_pi {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, CommGroup (G i)]
    (ℓ : ℕ) (c : ∀ i, G i ≃* G i) :
    Nat.card (minusPPart ℓ (MulEquiv.piCongrRight c)) = ∏ i, Nat.card (minusPPart ℓ (c i)) := by
  rw [← Nat.card_pi]
  refine Nat.card_congr
    { toFun := fun x i ↦ ⟨x.1 i, ⟨by
        obtain ⟨k, hk⟩ := x.2.1
        exact ⟨k, congrFun hk i⟩, congrFun x.2.2 i⟩⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).1, ⟨by
        choose k hk using fun i ↦ (f i).2.1
        refine ⟨Finset.univ.sup k, funext fun i ↦ ?_⟩
        change (f i).1 ^ (ℓ ^ Finset.univ.sup k) = 1
        have hle : k i ≤ Finset.univ.sup k := Finset.le_sup (Finset.mem_univ i)
        rw [← Nat.add_sub_of_le hle, pow_add, pow_mul, hk i, one_pow],
        funext fun i ↦ (f i).2.2⟩⟩
      left_inv := fun x ↦ Subtype.ext rfl
      right_inv := fun f ↦ funext fun i ↦ Subtype.ext rfl }

/-- **Exact multiplicativity of `Nat.card (minusPPart ℓ ·)` on equivariant short exact sequences**
`1 → A → B → C → 1` of finite commutative groups with involutions, for every odd prime `ℓ ≠ 2`. -/
theorem card_minusPPart_of_exact {A B C : Type*} [CommGroup A] [CommGroup B] [CommGroup C]
    [Finite A] [Finite B] [Finite C]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2)
    (cA : A ≃* A) (cB : B ≃* B) (cC : C ≃* C)
    (hcB : ∀ b, cB (cB b) = b)
    (f : A →* B) (g : B →* C)
    (hf_inj : Function.Injective f) (hg_surj : Function.Surjective g) (hex : f.range = g.ker)
    (hf_eq : ∀ a, f (cA a) = cB (f a)) (hg_eq : ∀ b, g (cB b) = cC (g b)) :
    Nat.card (minusPPart ℓ cB) = Nat.card (minusPPart ℓ cA) * Nat.card (minusPPart ℓ cC) := by
  have hℓp : ℓ.Prime := Fact.out
  let gMinus : minusPPart ℓ cB →* minusPPart ℓ cC :=
    { toFun := fun b ↦ ⟨g b.1, ⟨by
        obtain ⟨k, hk⟩ := b.2.1
        exact ⟨k, by rw [← map_pow, hk, map_one]⟩, by
        rw [← hg_eq, b.2.2, map_inv]⟩⟩
      map_one' := Subtype.ext (map_one g)
      map_mul' := fun x y ↦ Subtype.ext (map_mul g x.1 y.1) }
  have hgMinus_surj : Function.Surjective gMinus := by
    rintro ⟨z, ⟨r, hzr⟩, hzc⟩
    obtain ⟨b, rfl⟩ := hg_surj z
    -- Split `|B| = ℓ ^ k * m` with `Nat.Coprime (ℓ ^ k) m`; then `Nat.Coprime (2 * m) (ℓ ^ r)`.
    let k := (Nat.card B).factorization ℓ
    let m := Nat.card B / ℓ ^ k
    have hBm : ℓ ^ k * m = Nat.card B := Nat.ordProj_mul_ordCompl_eq_self (Nat.card B) ℓ
    have hm_cop : Nat.Coprime ℓ m := Nat.coprime_ordCompl hℓp Nat.card_pos.ne'
    have h2_cop : Nat.Coprime 2 ℓ :=
      (Nat.prime_two.coprime_iff_not_dvd).2 fun hdvd ↦
        hℓ (((Nat.prime_dvd_prime_iff_eq Nat.prime_two hℓp).1 hdvd).symm)
    have h2m_cop : Nat.Coprime (2 * m) (ℓ ^ r) :=
      (h2_cop.mul_left hm_cop.symm).pow_right r
    let u : ℤ := Nat.gcdA (2 * m) (ℓ ^ r)
    let v : ℤ := Nat.gcdB (2 * m) (ℓ ^ r)
    have hbez : (1 : ℤ) = (2 * m : ℤ) * u + (ℓ ^ r : ℤ) * v := by
      have h := Nat.gcd_eq_gcd_ab (2 * m) (ℓ ^ r)
      rw [h2m_cop.gcd_eq_one] at h
      exact_mod_cast h
    let b' : B := (b * (cB b)⁻¹) ^ ((m : ℤ) * u)
    have hb'_p : b' ∈ pPrimarySubgroup B ℓ := by
      refine ⟨k, ?_⟩
      dsimp only [b']
      rw [← zpow_natCast, ← zpow_mul,
        show ((m : ℤ) * u) * (ℓ ^ k : ℕ) = ((ℓ ^ k * m : ℕ) : ℤ) * u by push_cast; ring,
        hBm, zpow_mul, zpow_natCast]
      have _ : Fintype B := Fintype.ofFinite B
      rw [Nat.card_eq_fintype_card, pow_card_eq_one, one_zpow]
    have hb'_minus : cB b' = b'⁻¹ := by
      dsimp only [b']
      rw [map_zpow, map_mul, map_inv, hcB, ← inv_zpow, mul_inv_rev, inv_inv, mul_comm]
    have hgb' : g b' = g b := by
      dsimp only [b']
      rw [map_zpow, map_mul, map_inv, hg_eq, hzc, inv_inv, ← pow_two, ← zpow_natCast, ← zpow_mul,
        Nat.cast_ofNat]
      have hexp : (2 : ℤ) * ((m : ℤ) * u) = 1 - ((ℓ ^ r : ℕ) : ℤ) * v := by
        push_cast; linarith
      rw [hexp, zpow_sub, zpow_one, zpow_mul, zpow_natCast, hzr, one_zpow, inv_one, mul_one]
    exact ⟨⟨b', ⟨hb'_p, hb'_minus⟩⟩, Subtype.ext hgb'⟩
  let fMinus : minusPPart ℓ cA →* gMinus.ker :=
    { toFun := fun a ↦ ⟨⟨f a.1, ⟨by
        obtain ⟨k, hk⟩ := a.2.1
        exact ⟨k, by rw [← map_pow, hk, map_one]⟩, by
        rw [← hf_eq, a.2.2, map_inv]⟩⟩, by
        rw [MonoidHom.mem_ker]
        apply Subtype.ext
        change g (f a.1) = 1
        exact (MonoidHom.mem_ker.1 (hex.le ⟨a.1, rfl⟩))⟩
      map_one' := Subtype.ext (Subtype.ext (map_one f))
      map_mul' := fun x y ↦ Subtype.ext (Subtype.ext (map_mul f x.1 y.1)) }
  have hfMinus_bij : Function.Bijective fMinus := by
    refine ⟨fun x y h ↦ Subtype.ext (hf_inj (congrArg (fun t : gMinus.ker ↦ t.1.1) h)), ?_⟩
    rintro ⟨⟨b, ⟨k, hk⟩, hbc⟩, hgb⟩
    have hgb1 : g b = 1 := congrArg Subtype.val hgb
    obtain ⟨a, rfl⟩ := hex.ge (MonoidHom.mem_ker.2 hgb1)
    have ha_p : a ∈ pPrimarySubgroup A ℓ := ⟨k, hf_inj (by rw [map_pow, map_one]; exact hk)⟩
    have ha_m : cA a = a⁻¹ := hf_inj (by rw [hf_eq, hbc, map_inv])
    exact ⟨⟨a, ⟨ha_p, ha_m⟩⟩, Subtype.ext (Subtype.ext rfl)⟩
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup gMinus.ker
  have hq : Nat.card (minusPPart ℓ cB ⧸ gMinus.ker) = Nat.card (minusPPart ℓ cC) :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective gMinus hgMinus_surj).toEquiv
  have hker : Nat.card gMinus.ker = Nat.card (minusPPart ℓ cA) :=
    (Nat.card_congr (Equiv.ofBijective fMinus hfMinus_bij)).symm
  rw [hq, hker, mul_comm] at hlag
  exact hlag

end OddPrimaryPlusMinus

/-! ## Part 3: CM unit quotient, residue-unit fiber, & exact odd-`ℓ` minus ray class cardinality -/

section CMRayClassSmoothing

variable {H : Type} [Field H] [NumberField H] [IsCMField H]

/-- Complex conjugation as a group automorphism of `(𝓞 H)ˣ`. -/
def unitStarEquiv (H : Type) [Field H] [NumberField H] [IsCMField H] : (𝓞 H)ˣ ≃* (𝓞 H)ˣ where
  toFun := Units.map (starRingEnd (𝓞 H)).toMonoidHom
  invFun := Units.map (starRingEnd (𝓞 H)).toMonoidHom
  left_inv u := Units.ext (star_star (u : 𝓞 H))
  right_inv u := Units.ext (star_star (u : 𝓞 H))
  map_mul' := map_mul _

lemma unitStarEquiv_involutive (u : (𝓞 H)ˣ) :
    unitStarEquiv H (unitStarEquiv H u) = u := Units.ext (star_star (u : 𝓞 H))

private lemma unitStarEquiv_val (u : (𝓞 H)ˣ) :
    ((unitStarEquiv H u : 𝓞 H) : H) = star ((u : 𝓞 H) : H) :=
  New.coe_star_ringOfIntegers (u : 𝓞 H)

private lemma unitStarEquiv_mem_smoothIntUnits {T : Set (FinPlace H)}
    (hT_star : ∀ w, w ∈ T ↔ star w ∈ T) {u : (𝓞 H)ˣ} (hu : u ∈ smoothIntUnits H T) :
    unitStarEquiv H u ∈ smoothIntUnits H T := by
  intro w hw
  have h1 : (u : 𝓞 H) - 1 ∈ (star w).asIdeal := hu (star w) ((hT_star w).1 hw)
  have h2 : star ((u : 𝓞 H) - 1) ∈ w.asIdeal := New.mem_star_place.1 h1
  change star (u : 𝓞 H) - 1 ∈ w.asIdeal
  simpa using h2

/-- Complex conjugation induced on the finite unit quotient `(𝓞 H)ˣ ⧸ smoothIntUnits H T`. -/
def unitStarQuot (H : Type) [Field H] [NumberField H] [IsCMField H] (T : Set (FinPlace H))
    (hT_star : ∀ w, w ∈ T ↔ star w ∈ T) :
    ((𝓞 H)ˣ ⧸ smoothIntUnits H T) ≃* ((𝓞 H)ˣ ⧸ smoothIntUnits H T) := by
  let f : ((𝓞 H)ˣ ⧸ smoothIntUnits H T) →* ((𝓞 H)ˣ ⧸ smoothIntUnits H T) :=
    QuotientGroup.map (smoothIntUnits H T) (smoothIntUnits H T) (unitStarEquiv H).toMonoidHom
      (fun _ hu ↦ unitStarEquiv_mem_smoothIntUnits hT_star hu)
  have hinv : ∀ x, f (f x) = x := fun x ↦ by
    induction x using QuotientGroup.induction_on with
    | H u => exact congrArg QuotientGroup.mk (unitStarEquiv_involutive u)
  exact
    { toFun := f
      invFun := f
      left_inv := hinv
      right_inv := hinv
      map_mul' := map_mul f }

@[simp]
lemma unitStarQuot_mk {T : Set (FinPlace H)} (hT_star : ∀ w, w ∈ T ↔ star w ∈ T) (u : (𝓞 H)ˣ) :
    unitStarQuot H T hT_star (QuotientGroup.mk u) = QuotientGroup.mk (unitStarEquiv H u) := rfl

lemma unitStarQuot_involutive {T : Set (FinPlace H)} (hT_star : ∀ w, w ∈ T ↔ star w ∈ T)
    (x : (𝓞 H)ˣ ⧸ smoothIntUnits H T) :
    unitStarQuot H T hT_star (unitStarQuot H T hT_star x) = x :=
  (unitStarQuot H T hT_star).left_inv x

private lemma unit_mul_inv_star_mem_torsion (u : (𝓞 H)ˣ) :
    u * (unitStarEquiv H u)⁻¹ ∈ NumberField.Units.torsion H := by
  refine (NumberField.Units.mem_torsion H).2 fun w ↦ ?_
  have h1 : ((((unitStarEquiv H u)⁻¹ : (𝓞 H)ˣ) : 𝓞 H) : H) = (star ((u : 𝓞 H) : H))⁻¹ := by
    have h_prod : ((unitStarEquiv H u : 𝓞 H) : H) *
        ((((unitStarEquiv H u)⁻¹ : (𝓞 H)ˣ) : 𝓞 H) : H) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [unitStarEquiv_val] at h_prod
    exact eq_inv_of_mul_eq_one_right h_prod
  have h_mul : ((u * (unitStarEquiv H u)⁻¹ : (𝓞 H)ˣ) : H) =
      ((u : 𝓞 H) : H) * (star ((u : 𝓞 H) : H))⁻¹ := by
    change ((u : 𝓞 H) : H) * ((((unitStarEquiv H u)⁻¹ : (𝓞 H)ˣ) : 𝓞 H) : H) = _
    rw [h1]
  rw [h_mul, map_mul, map_inv₀]
  have h_star : w (star ((u : 𝓞 H) : H)) = w ((u : 𝓞 H) : H) := by
    rw [← w.norm_embedding_eq, ← w.norm_embedding_eq, New.map_star_complex, norm_star]
  have h_ne : w ((u : 𝓞 H) : H) ≠ 0 := by
    rw [ne_eq, map_eq_zero]
    exact NumberField.RingOfIntegers.coe_ne_zero_iff.2 (Units.ne_zero u)
  rw [h_star, mul_inv_cancel₀ h_ne]

private lemma unitStarEquiv_eq_inv_of_mem_torsion {ζ : (𝓞 H)ˣ}
    (hζ : ζ ∈ NumberField.Units.torsion H) : unitStarEquiv H ζ = ζ⁻¹ := by
  apply Units.ext
  apply Subtype.ext
  change ((unitStarEquiv H ζ : 𝓞 H) : H) = (((ζ⁻¹ : (𝓞 H)ˣ) : 𝓞 H) : H)
  rw [unitStarEquiv_val]
  have h_prod : ((ζ : 𝓞 H) : H) * star ((ζ : 𝓞 H) : H) = 1 := by
    refine NumberField.canonicalEmbedding_injective H (funext fun φ ↦ ?_)
    have h_norm : ‖φ ((ζ : 𝓞 H) : H)‖ = 1 :=
      (NumberField.Units.mem_torsion H).1 hζ (NumberField.InfinitePlace.mk φ)
    change φ (((ζ : 𝓞 H) : H) * star ((ζ : 𝓞 H) : H)) = φ 1
    rw [map_mul, map_one, New.map_star_complex, RCLike.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, h_norm, one_pow, Complex.ofReal_one]
  have h_inv : ((ζ : 𝓞 H) : H) * (((ζ⁻¹ : (𝓞 H)ˣ) : 𝓞 H) : H) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  exact mul_left_cancel₀ (NumberField.RingOfIntegers.coe_ne_zero_iff.2 (Units.ne_zero ζ))
    (h_prod.trans h_inv.symm)

/-- **Odd-`ℓ` minus-part cardinality of the CM unit quotient `(𝓞 H)ˣ / 𝓞_{H,T}ˣ`:**
for any CM field `H`, odd prime `ℓ ≠ 2`, and finite `star`-stable `T` whose smooth unit group
`smoothIntUnits H T` is torsion-free,
`Nat.card (minusPPart ℓ (unitStarQuot H T hT_star)) = ℓ ^ (NumberField.Units.torsionOrder H).factorization ℓ`. -/
theorem card_minusPPart_unitQuot_eq_torsion (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2)
    {T : Set (FinPlace H)} (hT_star : ∀ w, w ∈ T ↔ star w ∈ T)
    (hT_tf : ∀ u ∈ smoothIntUnits H T, IsOfFinOrder u → u = 1) :
    Nat.card (minusPPart ℓ (unitStarQuot H T hT_star)) =
      ℓ ^ (NumberField.Units.torsionOrder H).factorization ℓ := by
  let φ : pPrimarySubgroup (NumberField.Units.torsion H) ℓ →*
      minusPPart ℓ (unitStarQuot H T hT_star) :=
    { toFun := fun ζ ↦ ⟨QuotientGroup.mk ζ.1.1, ⟨by
        obtain ⟨k, hk⟩ := ζ.2
        refine ⟨k, ?_⟩
        rw [← QuotientGroup.mk_pow]
        have hk' : ζ.1.1 ^ (ℓ ^ k) = 1 := congrArg Subtype.val hk
        rw [hk', QuotientGroup.mk_one], by
        rw [unitStarQuot_mk, unitStarEquiv_eq_inv_of_mem_torsion ζ.1.2, QuotientGroup.mk_inv]⟩⟩
      map_one' := Subtype.ext (by rfl)
      map_mul' := fun x y ↦ Subtype.ext (by rfl) }
  have hφ_bij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_one]
      rintro ⟨⟨ζ, hζ_tors⟩, hζ_p⟩ h1
      have hmem : ζ ∈ smoothIntUnits H T :=
        (QuotientGroup.eq_one_iff ζ).1 (congrArg Subtype.val h1)
      have hfin : IsOfFinOrder ζ := by
        obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1
          (isOfFinOrder_of_finite (⟨ζ, hζ_tors⟩ : NumberField.Units.torsion H))
        exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, congrArg Subtype.val hpow⟩
      exact Subtype.ext (Subtype.ext (hT_tf ζ hmem hfin))
    · rintro ⟨x, ⟨k, hxk⟩, hx_star⟩
      induction x using QuotientGroup.induction_on with
      | H u =>
        let τ : NumberField.Units.torsion H :=
          ⟨u * (unitStarEquiv H u)⁻¹, unit_mul_inv_star_mem_torsion u⟩
        have hq2 : (QuotientGroup.mk u : (𝓞 H)ˣ ⧸ smoothIntUnits H T) ^ 2 =
            QuotientGroup.mk τ.1 := by
          rw [pow_two]
          change QuotientGroup.mk u * QuotientGroup.mk u =
            QuotientGroup.mk (u * (unitStarEquiv H u)⁻¹)
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← unitStarQuot_mk hT_star, hx_star, inv_inv]
        have hcop : Nat.Coprime 2 (ℓ ^ k) :=
          ((Nat.prime_two.coprime_iff_not_dvd).2 fun hdvd ↦
            hℓ (((Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).1 hdvd).symm)).pow_right k
        let a : ℤ := Nat.gcdA 2 (ℓ ^ k)
        let b : ℤ := Nat.gcdB 2 (ℓ ^ k)
        have hbez : (1 : ℤ) = 2 * a + (ℓ ^ k : ℤ) * b := by
          have h := Nat.gcd_eq_gcd_ab 2 (ℓ ^ k)
          rw [hcop.gcd_eq_one] at h
          exact_mod_cast h
        have hxa : QuotientGroup.mk (τ ^ a).1 =
            (QuotientGroup.mk u : (𝓞 H)ˣ ⧸ smoothIntUnits H T) := by
          have h2a : (2 : ℤ) * a = 1 - ((ℓ ^ k : ℕ) : ℤ) * b := by push_cast; linarith
          calc QuotientGroup.mk (τ ^ a).1
              = (QuotientGroup.mk τ.1 : (𝓞 H)ˣ ⧸ smoothIntUnits H T) ^ a := by
                change (QuotientGroup.mk' (smoothIntUnits H T)) (τ.1 ^ a) = _
                exact map_zpow (QuotientGroup.mk' (smoothIntUnits H T)) τ.1 a
            _ = ((QuotientGroup.mk u : (𝓞 H)ˣ ⧸ smoothIntUnits H T) ^ 2) ^ a := by rw [← hq2]
            _ = (QuotientGroup.mk u : (𝓞 H)ˣ ⧸ smoothIntUnits H T) ^ ((2 : ℤ) * a) := by
                rw [← zpow_natCast, ← zpow_mul, Nat.cast_ofNat]
            _ = (QuotientGroup.mk u : (𝓞 H)ˣ ⧸ smoothIntUnits H T) ^
                (1 - ((ℓ ^ k : ℕ) : ℤ) * b) := by rw [h2a]
            _ = QuotientGroup.mk u := by
                rw [zpow_sub, zpow_one, zpow_mul, zpow_natCast, hxk, one_zpow, inv_one, mul_one]
        have hτa_p : τ ^ a ∈ pPrimarySubgroup (NumberField.Units.torsion H) ℓ := by
          refine ⟨k, Subtype.ext ?_⟩
          have hmem : ((τ ^ a) ^ (ℓ ^ k)).1 ∈ smoothIntUnits H T := by
            rw [← QuotientGroup.eq_one_iff]
            change (QuotientGroup.mk' (smoothIntUnits H T)) ((τ ^ a).1 ^ (ℓ ^ k)) = 1
            rw [map_pow, QuotientGroup.mk'_apply, hxa, hxk]
          have hfin : IsOfFinOrder ((τ ^ a) ^ (ℓ ^ k)).1 := by
            obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1
              (isOfFinOrder_of_finite ((τ ^ a) ^ (ℓ ^ k)))
            exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, congrArg Subtype.val hpow⟩
          exact hT_tf _ hmem hfin
        exact ⟨⟨τ ^ a, hτa_p⟩, Subtype.ext hxa⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hφ_bij), card_pPrimarySubgroup ℓ]
  rfl

private lemma conjLoc_conjLoc {u w : FinPlace H} (h1 : star u = w) (h2 : star w = u)
    (z : New.LocField u) : New.conjLoc h2 (New.conjLoc h1 z) = z := by
  have h := congrArg (fun x : 𝔸f H ↦ x u) (star_star (New.singleAdele u z))
  rw [New.star_singleAdele h1, New.star_singleAdele h2] at h
  simpa using h

/-- Ring homomorphism between local integer rings `LocInt u →+* LocInt w` induced by complex
conjugation `star u = w`. -/
private def locIntStarHom {u w : FinPlace H} (h : star u = w) : New.LocInt u →+* New.LocInt w where
  toFun x := ⟨New.conjLoc h x.1, by
    change Valued.v (New.conjLoc h x.1) ≤ 1
    rw [New.v_conjLoc]
    exact x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

private def resFieldStarHom {u w : FinPlace H} (h : star u = w) :
    New.ResField u →+* New.ResField w :=
  Ideal.Quotient.lift (IsLocalRing.maximalIdeal (New.LocInt u))
    ((IsLocalRing.residue (New.LocInt w)).comp (locIntStarHom h))
    (fun x hx ↦ by
      have hx_lt : Valued.v x.1 < 1 := (Valued.v (R := New.LocField u)).mem_maximalIdeal_iff.1 hx
      have hlt : Valued.v ((locIntStarHom h x).1) < 1 := by
        simpa [locIntStarHom, New.v_conjLoc] using hx_lt
      exact (IsLocalRing.residue_eq_zero_iff _).2
        ((Valued.v (R := New.LocField w)).mem_maximalIdeal_iff.2 hlt))

/-- Ring isomorphism `ResField u ≃+* ResField w` induced by complex conjugation whenever
`star u = w`. -/
def resFieldStarIso {u w : FinPlace H} (h : star u = w) : New.ResField u ≃+* New.ResField w where
  toFun := resFieldStarHom h
  invFun := resFieldStarHom (by rw [← h, star_star])
  left_inv y := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    change IsLocalRing.residue (New.LocInt u) (locIntStarHom _ (locIntStarHom h x)) =
      IsLocalRing.residue (New.LocInt u) x
    congr 1
    exact Subtype.ext (conjLoc_conjLoc h (by rw [← h, star_star]) x.1)
  right_inv y := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    change IsLocalRing.residue (New.LocInt w) (locIntStarHom h (locIntStarHom _ x)) =
      IsLocalRing.residue (New.LocInt w) x
    congr 1
    exact Subtype.ext (conjLoc_conjLoc (by rw [← h, star_star]) h x.1)
  map_mul' := map_mul (resFieldStarHom h)
  map_add' := map_add (resFieldStarHom h)

lemma resFieldStarIso_reduceAt (w : FinPlace H) (a : New.Ô H) :
    resFieldStarIso (star_star w) (New.reduceAt (star w) a) = New.reduceAt w (star a) := rfl

lemma resFieldStarIso_algebraMap {u w : FinPlace H} (h : star u = w) (x : 𝓞 H) :
    resFieldStarIso h (algebraMap (𝓞 H) (New.ResField u) x) =
      algebraMap (𝓞 H) (New.ResField w) (star x) := by
  change IsLocalRing.residue (New.LocInt w) (locIntStarHom h (algebraMap (𝓞 H) (New.LocInt u) x)) =
    IsLocalRing.residue (New.LocInt w) (algebraMap (𝓞 H) (New.LocInt w) (star x))
  congr 1
  apply Subtype.ext
  change New.conjLoc h (algebraMap H (New.LocField u) (x : H)) =
    algebraMap H (New.LocField w) ((star x : 𝓞 H) : H)
  rw [New.coe_star_ringOfIntegers]
  exact New.locMap_algebraMap (starRingEnd H) _ (x : H)

private lemma star_sub_one_apply (a : 𝔸f H) (w : FinPlace H) :
    star a w - 1 = star (a - 1) w := by
  rw [star_sub, star_one]
  rfl

private lemma starIdeleHom_maps_rayIdele {T : Set (FinPlace H)}
    (hT_star : ∀ w, w ∈ T ↔ star w ∈ T) :
    (New.principalIdele.range ⊔ New.rayIdeleSubgroup H ∅ T).map (starIdeleHom H) ≤
      New.principalIdele.range ⊔ New.rayIdeleSubgroup H ∅ T := by
  rw [Subgroup.map_le_iff_le_comap]
  refine sup_le ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact Subgroup.mem_sup_left ⟨star x, by
      ext1
      change (algebraMap H (𝔸f H) ((star x : Hˣ) : H)) = star (algebraMap H (𝔸f H) (x : H))
      exact (New.star_algebraMap_finAdele (x : H)).symm⟩
  · intro a ha
    refine Subgroup.mem_sup_right ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · change Valued.v (star a.val w - 1) < 1
      rw [star_sub_one_apply, New.v_star_apply]
      exact ha.1 (star w) ((hT_star w).1 hw)
    · change Valued.v (star a.val w) = 1
      rw [New.v_star_apply]
      exact ha.2 (star w) (by
        simp only [Set.empty_union] at hw ⊢
        exact fun h ↦ hw ((hT_star w).2 h))

private lemma resUnitsStar_inv_aux {T : Set (FinPlace H)}
    (hT_star : ∀ w, w ∈ T ↔ star w ∈ T) (f : (w : T) → (New.ResField w.1)ˣ) (w : T) :
    Units.map (resFieldStarIso (star_star w.1)).toMonoidHom
      (Units.map (resFieldStarIso (star_star (star w.1))).toMonoidHom
        (f ⟨star (star w.1), (hT_star (star w.1)).1 ((hT_star w.1).1 w.2)⟩)) = f w := by
  rcases w with ⟨w, hw⟩
  apply Units.ext
  change resFieldStarIso (star_star w)
    (resFieldStarIso (star_star (star w))
      ((f ⟨star (star w), _⟩ : (New.ResField (star (star w)))ˣ) :
        New.ResField (star (star w)))) = (f ⟨w, hw⟩ : New.ResField w)
  have h2 : ∀ (u : FinPlace H) (hu : u = w) (hu_mem : u ∈ T),
      resFieldStarIso (star_star w)
        (resFieldStarIso (congrArg star hu) ((f ⟨u, hu_mem⟩ : (New.ResField u)ˣ) : New.ResField u)) =
      (f ⟨w, hw⟩ : New.ResField w) := by
    rintro u rfl hu_mem
    exact (resFieldStarIso (rfl : star u = star u)).left_inv (f ⟨u, hu_mem⟩ : New.ResField u)
  exact h2 (star (star w)) (star_star w) ((hT_star (star w)).1 ((hT_star w).1 hw))

/-- Complex conjugation involution on `∏_{w ∈ T} (ResField w)ˣ` for any `star`-stable `T`. -/
def resUnitsStar (H : Type) [Field H] [NumberField H] [IsCMField H] (T : Set (FinPlace H))
    (hT_star : ∀ w, w ∈ T ↔ star w ∈ T) :
    ((w : T) → (New.ResField w.1)ˣ) ≃* ((w : T) → (New.ResField w.1)ˣ) where
  toFun f w := Units.map (resFieldStarIso (star_star w.1)).toMonoidHom
    (f ⟨star w.1, (hT_star w.1).1 w.2⟩)
  invFun f w := Units.map (resFieldStarIso (star_star w.1)).toMonoidHom
    (f ⟨star w.1, (hT_star w.1).1 w.2⟩)
  left_inv f := funext fun w ↦ resUnitsStar_inv_aux hT_star f w
  right_inv f := funext fun w ↦ resUnitsStar_inv_aux hT_star f w
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _

lemma resUnitsStar_involutive {T : Set (FinPlace H)} (hT_star : ∀ w, w ∈ T ↔ star w ∈ T)
    (f : (w : T) → (New.ResField w.1)ˣ) :
    resUnitsStar H T hT_star (resUnitsStar H T hT_star f) = f :=
  (resUnitsStar H T hT_star).left_inv f

lemma globalUnitReduction_star {T : Set (FinPlace H)} (hT_star : ∀ w, w ∈ T ↔ star w ∈ T)
    (u : (𝓞 H)ˣ) :
    globalUnitReduction H T (unitStarEquiv H u) =
      resUnitsStar H T hT_star (globalUnitReduction H T u) := by
  ext w
  simp only [globalUnitReduction_apply, resUnitsStar, MulEquiv.coe_mk, Equiv.coe_fn_mk,
    Units.coe_map, unitStarEquiv]
  exact (resFieldStarIso_algebraMap (star_star w.1) (u : 𝓞 H)).symm

private lemma star_mem_idelesUnitOff_empty' {a : (𝔸f H)ˣ}
    (ha : a ∈ New.idelesUnitOff (K := H) ∅) : star a ∈ New.idelesUnitOff (K := H) ∅ := by
  rw [New.mem_idelesUnitOff] at ha ⊢
  intro w _
  change Valued.v (star a.val w) = 1
  rw [New.v_star_apply]
  exact ha (star w) (Set.notMem_empty _)

lemma rayUnitReduction_star {T : Set (FinPlace H)} (hT_star : ∀ w, w ∈ T ↔ star w ∈ T)
    (a : New.idelesUnitOff (K := H) ∅) :
    rayUnitReduction H T ⟨star a.1, star_mem_idelesUnitOff_empty' a.2⟩ =
      resUnitsStar H T hT_star (rayUnitReduction H T a) := by
  ext w
  exact (resFieldStarIso_reduceAt w.1 ⟨a.1.val, New.mem_Ô.2 fun v ↦
    ((New.mem_idelesUnitOff.1 a.2) v (Set.notMem_empty v)).le⟩).symm

/-- Complex conjugation involution on the idelic `T`-ray class group `IdeleRayClassGroup H ∅ T`
for any `star`-stable `T`. -/
def starIdeleRayEquiv (H : Type) [Field H] [NumberField H] [IsCMField H] (T : Set (FinPlace H))
    (hT_star : ∀ w, w ∈ T ↔ star w ∈ T) :
    New.IdeleRayClassGroup H ∅ T ≃* New.IdeleRayClassGroup H ∅ T :=
  let f : New.IdeleRayClassGroup H ∅ T →* New.IdeleRayClassGroup H ∅ T :=
    QuotientGroup.map (New.principalIdele.range ⊔ New.rayIdeleSubgroup H ∅ T)
      (New.principalIdele.range ⊔ New.rayIdeleSubgroup H ∅ T) (starIdeleHom H)
      (Subgroup.map_le_iff_le_comap.1 (starIdeleHom_maps_rayIdele hT_star))
  { toFun := f
    invFun := f
    left_inv := fun x ↦ by
      induction x using QuotientGroup.induction_on with
      | H a => exact congrArg QuotientGroup.mk (star_star a)
    right_inv := fun x ↦ by
      induction x using QuotientGroup.induction_on with
      | H a => exact congrArg QuotientGroup.mk (star_star a)
    map_mul' := map_mul f }

@[simp]
lemma starIdeleRayEquiv_mk {T : Set (FinPlace H)} (hT_star : ∀ w, w ∈ T ↔ star w ∈ T)
    (a : (𝔸f H)ˣ) :
    starIdeleRayEquiv H T hT_star (QuotientGroup.mk a) = QuotientGroup.mk (star a) := rfl

lemma starIdeleRayEquiv_involutive {T : Set (FinPlace H)} (hT_star : ∀ w, w ∈ T ↔ star w ∈ T)
    (x : New.IdeleRayClassGroup H ∅ T) :
    starIdeleRayEquiv H T hT_star (starIdeleRayEquiv H T hT_star x) = x :=
  (starIdeleRayEquiv H T hT_star).left_inv x

lemma resUnitsToIdeleRay_star {T : Set (FinPlace H)} (hT : T.Finite)
    (hT_star : ∀ w, w ∈ T ↔ star w ∈ T) (f : (w : T) → (New.ResField w.1)ˣ) :
    resUnitsToIdeleRay H T hT (resUnitsStar H T hT_star f) =
      starIdeleRayEquiv H T hT_star (resUnitsToIdeleRay H T hT f) := by
  obtain ⟨a, rfl⟩ := rayUnitReduction_surjective hT f
  rw [← rayUnitReduction_star hT_star a, resUnitsToIdeleRay_rayUnitReduction,
    resUnitsToIdeleRay_rayUnitReduction, starIdeleRayEquiv_mk]

lemma ideleRayToEmpty_star {T : Set (FinPlace H)} (hT_star : ∀ w, w ∈ T ↔ star w ∈ T)
    (x : New.IdeleRayClassGroup H ∅ T) :
    ideleRayToEmpty H T (starIdeleRayEquiv H T hT_star x) =
      starIdeleClassEquiv H (ideleRayToEmpty H T x) := by
  induction x using QuotientGroup.induction_on with
  | H a => rfl

/-! ### CM place fibers over `maximalRealSubfield H` and odd-`ℓ` minus residue-unit cardinality -/

lemma below_maximalRealSubfield_star (w : FinPlace H) :
    (star w).below (maximalRealSubfield H) = w.below (maximalRealSubfield H) := by
  apply HeightOneSpectrum.ext
  ext x
  change RingOfIntegers.mapRingHom (algebraMap (maximalRealSubfield H) H) x ∈ (star w).asIdeal ↔
    RingOfIntegers.mapRingHom (algebraMap (maximalRealSubfield H) H) x ∈ w.asIdeal
  rw [New.mem_star_place]
  have hx : star (RingOfIntegers.mapRingHom (algebraMap (maximalRealSubfield H) H) x) =
      RingOfIntegers.mapRingHom (algebraMap (maximalRealSubfield H) H) x :=
    Subtype.ext ((New.coe_star_ringOfIntegers _).trans
      (New.mem_maximalRealSubfield_iff_star_eq.1 ((x : maximalRealSubfield H).2)))
  rw [hx]

omit [IsCMField H] in
lemma finite_placesAbove_maximalRealSubfield (v : FinPlace (maximalRealSubfield H)) :
    {w : FinPlace H | w.below (maximalRealSubfield H) = v}.Finite := by
  have hmem : (FinPlace.comap (algebraMap (maximalRealSubfield H) H) ⁻¹' {v})ᶜ ∈ Filter.cofinite := by
    simpa [Set.preimage_compl] using
      New.tendsto_place_comap_cofinite (algebraMap (maximalRealSubfield H) H)
        (Set.finite_singleton v).compl_mem_cofinite
  have hfin := Filter.mem_cofinite.1 hmem
  rwa [compl_compl] at hfin

private def cmStarAlgEquiv (H : Type) [Field H] [NumberField H] [IsCMField H] :
    H ≃ₐ[maximalRealSubfield H] H where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_mul' a b := by rw [star_mul, mul_comm]
  map_add' := star_add
  commutes' x := New.mem_maximalRealSubfield_iff_star_eq.1 x.2

private lemma cmStarAlgEquiv_ne_one : cmStarAlgEquiv H ≠ 1 := by
  intro h1
  have htop : maximalRealSubfield H = ⊤ := by
    ext x
    simp only [Subfield.mem_top, iff_true, New.mem_maximalRealSubfield_iff_star_eq]
    exact AlgEquiv.congr_fun h1 x
  have hfr : Module.finrank (maximalRealSubfield H) H = 2 :=
    Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield H) H
  have h1' : Module.finrank (maximalRealSubfield H) H = 1 := by
    have heq : maximalRealSubfield H ≃ₐ[maximalRealSubfield H] H :=
      AlgEquiv.ofBijective (Algebra.ofId (maximalRealSubfield H) H)
        ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, htop ▸ Subfield.mem_top x⟩, rfl⟩⟩
    rw [← LinearEquiv.finrank_eq heq.toLinearEquiv, Module.finrank_self]
  omega

private lemma gal_cm_eq_one_or_star (σ : H ≃ₐ[maximalRealSubfield H] H) :
    σ = 1 ∨ σ = cmStarAlgEquiv H := by
  have hcard : Fintype.card (H ≃ₐ[maximalRealSubfield H] H) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    exact Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield H) H
  have hpair : ({1, cmStarAlgEquiv H} : Finset (H ≃ₐ[maximalRealSubfield H] H)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair (cmStarAlgEquiv_ne_one (H := H)).symm, hcard]
  have hmem : σ ∈ ({1, cmStarAlgEquiv H} : Finset (H ≃ₐ[maximalRealSubfield H] H)) := by
    rw [hpair]; exact Finset.mem_univ σ
  simpa using hmem

private lemma fiber_eq_pair_or_singleton (v : FinPlace (maximalRealSubfield H))
    {w₀ : FinPlace H} (hw₀ : w₀.below (maximalRealSubfield H) = v) :
    {w : FinPlace H | w.below (maximalRealSubfield H) = v} = {w₀, star w₀} := by
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hw
    obtain ⟨σ, hσ⟩ := FinPlace.exists_gal_comap_eq (K := maximalRealSubfield H) (L := H)
      (hw₀.trans hw.symm)
    rcases gal_cm_eq_one_or_star σ with rfl | rfl
    · left
      rw [← hσ]
      exact HeightOneSpectrum.ext (by ext x; rfl)
    · right
      rw [← hσ]
      exact HeightOneSpectrum.ext (by
        ext x
        change RingOfIntegers.mapRingHom (cmStarAlgEquiv H).toRingHom x ∈ w₀.asIdeal ↔
          star x ∈ w₀.asIdeal
        have hx : RingOfIntegers.mapRingHom (cmStarAlgEquiv H).toRingHom x = star x := by
          apply NumberField.RingOfIntegers.coe_injective
          exact (New.coe_star_ringOfIntegers x).symm
        rw [hx])
  · rintro (rfl | rfl)
    · exact hw₀
    · rw [below_maximalRealSubfield_star, hw₀]

lemma q_eq_pow_inertiaDeg_below {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (w : FinPlace L) :
    w.q = (w.below F).q ^ w.asIdeal.inertiaDeg (𝓞 F) := by
  obtain ⟨p, hp, hp_mem⟩ := New.OddPart.exists_prime_natCast_mem (w.below F)
  have _ : Fact p.Prime := ⟨hp⟩
  have hp_w : (p : 𝓞 L) ∈ w.asIdeal := by
    have h1 : algebraMap (𝓞 F) (𝓞 L) (p : 𝓞 F) ∈ w.asIdeal := hp_mem
    simpa only [map_natCast] using h1
  have h1 : (w.below F).q = p ^ (w.below F).asIdeal.inertiaDeg ℤ :=
    (w.below F).q_eq_pow_inertiaDeg hp_mem
  have h2 : w.q = p ^ w.asIdeal.inertiaDeg ℤ := w.q_eq_pow_inertiaDeg hp_w
  have _ : w.asIdeal.LiesOver (w.below F).asIdeal := ⟨rfl⟩
  have ht : w.asIdeal.inertiaDeg ℤ =
      (w.below F).asIdeal.inertiaDeg ℤ * w.asIdeal.inertiaDeg (𝓞 F) :=
    Ideal.inertiaDeg_tower (R := ℤ) (w.below F).asIdeal w.asIdeal
  rw [h2, h1, ← pow_mul, ht]

/-- Canonical ring isomorphism `(𝓞 L ⧸ w.asIdeal) ≃+* ResField w`. -/
private def quotIdealEquivResField {L : Type*} [Field L] [NumberField L] (w : FinPlace L) :
    (𝓞 L ⧸ w.asIdeal) ≃+* New.ResField w :=
  RingEquiv.ofBijective
    (Ideal.Quotient.lift w.asIdeal (algebraMap (𝓞 L) (New.ResField w))
      (fun _ hx ↦ New.algebraMap_ResField_eq_zero.2 hx))
    ⟨(RingHom.injective_iff_ker_eq_bot _).2 (by
      rw [RingHom.ker_eq_bot_iff_eq_zero]
      intro y hy
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.Quotient.eq_zero_iff_mem.2 (New.algebraMap_ResField_eq_zero.1 hy)),
     fun z ↦ by
       obtain ⟨x, rfl⟩ := New.algebraMap_ResField_surjective w z
       exact ⟨Ideal.Quotient.mk _ x, rfl⟩⟩

/-- Ring homomorphism `ResField v →+* ResField w` when `w.below F = v`. -/
private def resFieldIncl {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] {v : FinPlace F} {w : FinPlace L} (h : w.below F = v) :
    New.ResField v →+* New.ResField w :=
  ((quotIdealEquivResField w).toRingHom.comp
    (Ideal.quotientMap w.asIdeal (algebraMap (𝓞 F) (𝓞 L)) (fun x hx ↦ by
      rw [← h] at hx; exact hx))).comp
    (quotIdealEquivResField v).symm.toRingHom

private lemma resFieldIncl_algebraMap {F L : Type*} [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] {v : FinPlace F} {w : FinPlace L} (h : w.below F = v)
    (x : 𝓞 F) :
    resFieldIncl h (algebraMap (𝓞 F) (New.ResField v) x) =
      algebraMap (𝓞 L) (New.ResField w) (algebraMap (𝓞 F) (𝓞 L) x) := by
  unfold resFieldIncl
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  have h1 : (quotIdealEquivResField v).symm (algebraMap (𝓞 F) (New.ResField v) x) =
      Ideal.Quotient.mk v.asIdeal x := by
    apply (quotIdealEquivResField v).injective
    rw [RingEquiv.apply_symm_apply]
    rfl
  rw [h1]
  rfl

private lemma resFieldStarIso_resFieldIncl {v : FinPlace (maximalRealSubfield H)}
    {w : FinPlace H} (hw : w.below (maximalRealSubfield H) = v) (hw_star : star w = w)
    (y : New.ResField v) :
    resFieldStarIso hw_star (resFieldIncl hw y) = resFieldIncl hw y := by
  obtain ⟨x, rfl⟩ := New.algebraMap_ResField_surjective v y
  rw [resFieldIncl_algebraMap, resFieldStarIso_algebraMap]
  have hx : star (algebraMap (𝓞 (maximalRealSubfield H)) (𝓞 H) x) =
      algebraMap (𝓞 (maximalRealSubfield H)) (𝓞 H) x :=
    Subtype.ext ((New.coe_star_ringOfIntegers _).trans
      (New.mem_maximalRealSubfield_iff_star_eq.1 ((x : maximalRealSubfield H).2)))
  rw [hx]

/-- When `w : FinPlace H` is inert over `v = w.below H⁺` (`inertiaDeg = 2`), complex conjugation
induces a nontrivial automorphism on `ResField w`. -/
private lemma resFieldStarIso_ne_refl_of_inert {v : FinPlace (maximalRealSubfield H)}
    {w : FinPlace H} (hw : w.below (maximalRealSubfield H) = v) (hw_star : star w = w)
    (hf : w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) = 2) :
    resFieldStarIso hw_star ≠ RingEquiv.refl (New.ResField w) := by
  have _ : w.asIdeal.LiesOver v.asIdeal := ⟨by rw [← hw]; rfl⟩
  have _ : v.asIdeal.IsMaximal := v.isMaximal
  have _ : w.asIdeal.IsMaximal := w.isMaximal
  let F := maximalRealSubfield H
  let k := 𝓞 F ⧸ v.asIdeal
  let K := 𝓞 H ⧸ w.asIdeal
  have hcard_k : Nat.card k = v.q := (Ideal.absNorm_apply v.asIdeal).symm
  have hcard_K : Nat.card K = w.q := (Ideal.absNorm_apply w.asIdeal).symm
  have _ : Finite k := Nat.finite_of_card_ne_zero (hcard_k ▸ (lt_trans zero_lt_one v.one_lt_q).ne')
  have _ : Finite K := Nat.finite_of_card_ne_zero (hcard_K ▸ (lt_trans zero_lt_one w.one_lt_q).ne')
  have hfr : Module.finrank k K = 2 := by
    have hpow := Module.natCard_eq_pow_finrank (K := k) (V := K)
    rw [hcard_k, hcard_K, q_eq_pow_inertiaDeg_below (F := F) w, hw, hf] at hpow
    exact (Nat.pow_right_injective v.one_lt_q hpow).symm
  have hcard_gal : Nat.card (K ≃ₐ[k] K) = 2 := by
    rw [IsGalois.card_aut_eq_finrank]
    exact hfr
  have _ : Nontrivial (K ≃ₐ[k] K) :=
    Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨frob, hfrob_ne⟩ := exists_ne (1 : K ≃ₐ[k] K)
  -- Lift `frob` via `Ideal.Quotient.stabilizerHom_surjective` to `Gal(H / H⁺)`.
  obtain ⟨⟨σ, hσ_stab⟩, hσ_eq⟩ :=
    Ideal.Quotient.stabilizerHom_surjective (A := 𝓞 F) (B := 𝓞 H) (G := H ≃ₐ[F] H)
      v.asIdeal w.asIdeal frob
  have hσ_ne : σ ≠ 1 := by
    intro h1
    apply hfrob_ne
    rw [← hσ_eq]
    have hsub1 : (⟨σ, hσ_stab⟩ : MulAction.stabilizer (H ≃ₐ[F] H) w.asIdeal) = 1 := Subtype.ext h1
    rw [hsub1, map_one]
  have hσ_star : σ = cmStarAlgEquiv H := (gal_cm_eq_one_or_star σ).resolve_left hσ_ne
  intro hrefl
  apply hfrob_ne
  ext y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h_apply := AlgEquiv.congr_fun hσ_eq (Ideal.Quotient.mk w.asIdeal x)
  rw [← h_apply]
  change Ideal.Quotient.mk w.asIdeal (RingOfIntegers.mapRingHom σ.toRingHom x) =
    Ideal.Quotient.mk w.asIdeal x
  have hstar_eq : RingOfIntegers.mapRingHom σ.toRingHom x = star x := by
    apply Subtype.ext
    rw [hσ_star]
    exact (New.coe_star_ringOfIntegers x).symm
  rw [hstar_eq, Ideal.Quotient.eq]
  have hres := RingEquiv.congr_fun hrefl (algebraMap (𝓞 H) (New.ResField w) x)
  rw [resFieldStarIso_algebraMap] at hres
  have h0 : algebraMap (𝓞 H) (New.ResField w) (star x - x) = 0 := by
    rw [map_sub, hres, RingEquiv.refl_apply, sub_self]
  exact New.algebraMap_ResField_eq_zero.1 h0

/-- **Exact odd-`ℓ` minus-part residue-unit fiber cardinality** for every finite place
`v : FinPlace (maximalRealSubfield H)` (covering split, ramified, and inert primes uniformly in
every residue characteristic, including characteristic `2`):
`Nat.card (minusPPart ℓ (resUnitsStar H T_v _)) * ℓ ^ (v.q - 1).factorization ℓ = ∏ w | v, ℓ ^ (w.q - 1).factorization ℓ`. -/
theorem card_minusPPart_resUnits_fiber (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2)
    (v : FinPlace (maximalRealSubfield H)) :
    let T_v : Set (FinPlace H) := {w | w.below (maximalRealSubfield H) = v}
    have hTv_star : ∀ w, w ∈ T_v ↔ star w ∈ T_v := fun w ↦ by
      simp [T_v, below_maximalRealSubfield_star]
    let hTv_fin : T_v.Finite := finite_placesAbove_maximalRealSubfield v
    Nat.card (minusPPart ℓ (resUnitsStar H T_v hTv_star)) * ℓ ^ (v.q - 1).factorization ℓ =
      ∏ w ∈ hTv_fin.toFinset, ℓ ^ (w.q - 1).factorization ℓ := by
  intro T_v hTv_star hTv_fin
  have _ : Finite T_v := hTv_fin.to_subtype
  have _ : Finite ((w : T_v) → (New.ResField w.1)ˣ) := Pi.finite
  have hℓp : ℓ.Prime := Fact.out
  -- Step 1: `Nat.card (plusPPart ℓ (resUnitsStar H T_v hTv_star)) = ℓ ^ (v.q - 1).factorization ℓ`.
  have hplus : Nat.card (plusPPart ℓ (resUnitsStar H T_v hTv_star)) =
      ℓ ^ (v.q - 1).factorization ℓ := by
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : FinPlace H, w₀.below (maximalRealSubfield H) = v :=
      FinPlace.comap_surjective (algebraMap (maximalRealSubfield H) H) v
    have hTv_eq : T_v = {w₀, star w₀} := fiber_eq_pair_or_singleton v hw₀
    have hefg : T_v.ncard * (w₀.asIdeal.ramificationIdx (𝓞 (maximalRealSubfield H)) *
        w₀.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H))) = 2 := by
      have h1 := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg
        (K := maximalRealSubfield H) (L := H) w₀
      rw [hw₀, Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield H) H] at h1
      exact h1
    have hq_w0 : w₀.q = v.q ^ w₀.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) := by
      rw [q_eq_pow_inertiaDeg_below (F := maximalRealSubfield H) w₀, hw₀]
    by_cases hsplit : star w₀ = w₀
    · -- Non-split: `T_v = {w₀}`, so `g = 1` and `e * f = 2`, hence `f = 1` or `f = 2`.
      have hTv_sing : T_v = {w₀} := by rw [hTv_eq, hsplit, Set.pair_eq_singleton]
      have hg1 : T_v.ncard = 1 := by rw [hTv_sing, Set.ncard_singleton]
      rw [hg1, one_mul] at hefg
      -- Build the canonical embedding `(ResField v)ˣ →* plusPPart ℓ` and prove it is bijective on `ℓ`-parts.
      let emb : pPrimarySubgroup (New.ResField v)ˣ ℓ →*
          plusPPart ℓ (resUnitsStar H T_v hTv_star) :=
        { toFun := fun u ↦ ⟨fun w ↦
            Units.map (resFieldIncl w.2).toMonoidHom u.1, ⟨by
              obtain ⟨k, hk⟩ := u.2
              refine ⟨k, funext fun w ↦ ?_⟩
              change (Units.map (resFieldIncl w.2).toMonoidHom u.1) ^ (ℓ ^ k) = 1
              rw [← map_pow, hk, map_one],
            funext fun ⟨w, hw⟩ ↦ Units.ext (by
              have hw_eq : w = w₀ := by
                have hm : w ∈ T_v := hw
                rw [hTv_sing, Set.mem_singleton_iff] at hm
                exact hm
              subst hw_eq
              change resFieldStarIso (star_star w)
                ((Units.map (resFieldIncl _).toMonoidHom u.1 : (New.ResField (star w))ˣ) :
                  New.ResField (star w)) =
                resFieldIncl hw (u.1 : New.ResField v)
              have h2 : ∀ (w' : FinPlace H) (hw' : w' = w) (hw'_mem : w' ∈ T_v),
                  resFieldStarIso (congrArg star hw' |>.trans hsplit)
                    (resFieldIncl hw'_mem (u.1 : New.ResField v)) =
                    resFieldIncl hw (u.1 : New.ResField v) := by
                rintro w' rfl _
                exact resFieldStarIso_resFieldIncl hw hsplit (u.1 : New.ResField v)
              exact h2 (star w) hsplit ((hTv_star w).1 hw))⟩⟩
          map_one' := Subtype.ext (funext fun _ ↦ map_one _)
          map_mul' := fun x y ↦ Subtype.ext (funext fun _ ↦ map_mul _ _ _) }
      have hemb_bij : Function.Bijective emb := by
        refine ⟨?_, ?_⟩
        · intro x y hxy
          have h0 := congrFun (congrArg Subtype.val hxy) ⟨w₀, hw₀⟩
          exact Subtype.ext (Units.ext ((resFieldIncl hw₀).injective (congrArg Units.val h0)))
        · rintro ⟨f, ⟨k, hfk⟩, hf_fix⟩
          -- Show `f ⟨w₀, hw₀⟩` lies in the image of `resFieldIncl hw₀`.
          have hfix_w0 : resFieldStarIso hsplit (f ⟨w₀, hw₀⟩ : New.ResField w₀) =
              (f ⟨w₀, hw₀⟩ : New.ResField w₀) := by
            have h0 := congrArg Units.val (congrFun hf_fix ⟨w₀, hw₀⟩)
            change resFieldStarIso (star_star w₀)
              ((f ⟨star w₀, (hTv_star w₀).1 hw₀⟩ : (New.ResField (star w₀))ˣ) :
                New.ResField (star w₀)) = (f ⟨w₀, hw₀⟩ : New.ResField w₀) at h0
            have h3 : ∀ (u : FinPlace H) (hu : u = w₀) (hu_mem : u ∈ T_v),
                resFieldStarIso (congrArg star hu |>.trans hsplit)
                  ((f ⟨u, hu_mem⟩ : (New.ResField u)ˣ) : New.ResField u) =
                resFieldStarIso hsplit ((f ⟨w₀, hw₀⟩ : (New.ResField w₀)ˣ) : New.ResField w₀) := by
              rintro u rfl _; rfl
            rw [← h3 (star w₀) hsplit ((hTv_star w₀).1 hw₀)]
            exact h0
          have h_in_range : ∃ y : New.ResField v,
              resFieldIncl hw₀ y = (f ⟨w₀, hw₀⟩ : New.ResField w₀) := by
            have hf_le : w₀.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) ≤ 2 := by
              have hdvd : w₀.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) ∣ 2 :=
                ⟨w₀.asIdeal.ramificationIdx (𝓞 (maximalRealSubfield H)), by rw [mul_comm]; exact hefg.symm⟩
              exact Nat.le_of_dvd (by decide) hdvd
            have hf_pos : 0 < w₀.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) :=
              Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hefg
            have hf_cases : w₀.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) = 1 ∨
                w₀.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) = 2 := by omega
            rcases hf_cases with hf1 | hf2
            · -- Ramified (`f = 1`): `resFieldIncl hw₀` is a bijection by cardinality `v.q = w₀.q`.
              have hcard_eq : Nat.card (New.ResField v) = Nat.card (New.ResField w₀) := by
                rw [New.card_ResField, New.card_ResField, hq_w0, hf1, pow_one]
              exact ((Nat.bijective_iff_injective_and_card (resFieldIncl hw₀)).2
                ⟨(resFieldIncl hw₀).injective, hcard_eq⟩).2 _
            · -- Inert (`f = 2`): fixed subfield of nontrivial `resFieldStarIso hsplit` has degree 1 over `ResField v`.
              let _ : Algebra (New.ResField v) (New.ResField w₀) := (resFieldIncl hw₀).toAlgebra
              let K₀ : IntermediateField (New.ResField v) (New.ResField w₀) :=
                { carrier := {z : New.ResField w₀ | resFieldStarIso hsplit z = z}
                  mul_mem' := fun {a b} ha hb ↦ by change resFieldStarIso hsplit (a * b) = _; rw [map_mul, ha, hb]
                  one_mem' := map_one _
                  add_mem' := fun {a b} ha hb ↦ by change resFieldStarIso hsplit (a + b) = _; rw [map_add, ha, hb]
                  zero_mem' := map_zero _
                  inv_mem' := fun {a} ha ↦ by change resFieldStarIso hsplit a⁻¹ = _; rw [map_inv₀, ha]
                  algebraMap_mem' := fun y ↦ resFieldStarIso_resFieldIncl hw₀ hsplit y }
              have hK₀_ne_top : K₀ ≠ ⊤ := by
                intro htop
                apply resFieldStarIso_ne_refl_of_inert hw₀ hsplit hf2
                ext z
                have hz : z ∈ K₀ := htop ▸ IntermediateField.mem_top
                exact hz
              have hfr_tot : Module.finrank (New.ResField v) (New.ResField w₀) = 2 := by
                have hpow := Module.natCard_eq_pow_finrank (K := New.ResField v) (V := New.ResField w₀)
                rw [New.card_ResField, New.card_ResField, hq_w0, hf2] at hpow
                exact (Nat.pow_right_injective v.one_lt_q hpow).symm
              have hdiv := Module.finrank_mul_finrank (New.ResField v) K₀ (New.ResField w₀)
              rw [hfr_tot] at hdiv
              have hfr_K₀_ne2 : Module.finrank (New.ResField v) K₀ ≠ 2 := by
                intro h2
                apply hK₀_ne_top
                rw [eq_top_iff]
                have hcard_eq : Nat.card K₀ = Nat.card (New.ResField w₀) := by
                  rw [Module.natCard_eq_pow_finrank (K := New.ResField v) (V := K₀),
                    Module.natCard_eq_pow_finrank (K := New.ResField v) (V := New.ResField w₀),
                    h2, hfr_tot]
                intro z _
                have hsurj := ((Nat.bijective_iff_injective_and_card (Subtype.val : K₀ → New.ResField w₀)).2
                  ⟨Subtype.val_injective, hcard_eq⟩).2 z
                obtain ⟨⟨z', hz'⟩, rfl⟩ := hsurj
                exact hz'
              have hfr_K₀_eq1 : Module.finrank (New.ResField v) K₀ = 1 := by
                have hpos : 0 < Module.finrank (New.ResField v) K₀ :=
                  Module.finrank_pos (R := New.ResField v) (M := K₀)
                have hle : Module.finrank (New.ResField v) K₀ ≤ 2 :=
                  Nat.le_of_dvd (by decide) ⟨Module.finrank K₀ (New.ResField w₀), hdiv.symm⟩
                omega
              have hcard_eq : Nat.card (New.ResField v) = Nat.card K₀ := by
                rw [Module.natCard_eq_pow_finrank (K := New.ResField v) (V := K₀), hfr_K₀_eq1, pow_one]
              let incl₀ : New.ResField v → K₀ := fun y ↦
                ⟨resFieldIncl hw₀ y, resFieldStarIso_resFieldIncl hw₀ hsplit y⟩
              have hincl₀_inj : Function.Injective incl₀ := fun a b h ↦
                (resFieldIncl hw₀).injective (congrArg Subtype.val h)
              obtain ⟨y, hy⟩ := ((Nat.bijective_iff_injective_and_card incl₀).2
                ⟨hincl₀_inj, hcard_eq⟩).2 ⟨(f ⟨w₀, hw₀⟩ : New.ResField w₀), hfix_w0⟩
              exact ⟨y, congrArg Subtype.val hy⟩
          obtain ⟨y, hy⟩ := h_in_range
          have hy_ne : y ≠ 0 := fun h0 ↦ (f ⟨w₀, hw₀⟩).ne_zero (by rw [← hy, h0, map_zero])
          let u : (New.ResField v)ˣ := Units.mk0 y hy_ne
          have hu_p : u ∈ pPrimarySubgroup (New.ResField v)ˣ ℓ := by
            refine ⟨k, Units.ext ((resFieldIncl hw₀).injective ?_)⟩
            change resFieldIncl hw₀ (y ^ (ℓ ^ k)) = resFieldIncl hw₀ 1
            rw [map_pow, map_one, hy]
            exact congrArg Units.val (congrFun hfk ⟨w₀, hw₀⟩)
          refine ⟨⟨u, hu_p⟩, Subtype.ext (funext fun ⟨w, hw⟩ ↦ ?_)⟩
          have hw_eq : w = w₀ := by
            have hm : w ∈ T_v := hw
            rw [hTv_sing, Set.mem_singleton_iff] at hm
            exact hm
          subst hw_eq
          exact Units.ext hy
      rw [← Nat.card_congr (Equiv.ofBijective emb hemb_bij), card_pPrimarySubgroup ℓ]
      have _ : Fintype (New.ResField v) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, New.card_ResField]
    · -- Split: `star w₀ ≠ w₀`, `T_v = {w₀, star w₀}`, `g = 2`, `e = 1`, `f = 1`, `w₀.q = v.q`.
      have hg2 : T_v.ncard = 2 := by rw [hTv_eq, Set.ncard_pair (Ne.symm hsplit)]
      rw [hg2] at hefg
      have hf1 : w₀.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) = 1 := by
        have : w₀.asIdeal.ramificationIdx (𝓞 (maximalRealSubfield H)) *
            w₀.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) = 1 := by omega
        exact (mul_eq_one.1 this).2
      have hq_eq : w₀.q = v.q := by rw [hq_w0, hf1, pow_one]
      let eval0 : plusPPart ℓ (resUnitsStar H T_v hTv_star) →*
          pPrimarySubgroup (New.ResField w₀)ˣ ℓ :=
        { toFun := fun f ↦ ⟨f.1 ⟨w₀, hw₀⟩, by
            obtain ⟨k, hk⟩ := f.2.1
            exact ⟨k, congrFun hk ⟨w₀, hw₀⟩⟩⟩
          map_one' := Subtype.ext rfl
          map_mul' := fun _ _ ↦ Subtype.ext rfl }
      have heval0_bij : Function.Bijective eval0 := by
        refine ⟨?_, ?_⟩
        · intro f g hfg
          have h0 : f.1 ⟨w₀, hw₀⟩ = g.1 ⟨w₀, hw₀⟩ := congrArg Subtype.val hfg
          refine Subtype.ext (funext fun ⟨w, hw⟩ ↦ ?_)
          have hw_mem : w = w₀ ∨ w = star w₀ := by
            have hm : w ∈ T_v := hw
            rwa [hTv_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
          rcases hw_mem with rfl | rfl
          · exact h0
          · have hf_star := congrFun f.2.2 ⟨star w₀, (hTv_star w₀).1 hw₀⟩
            have hg_star := congrFun g.2.2 ⟨star w₀, (hTv_star w₀).1 hw₀⟩
            rw [← hf_star, ← hg_star]
            change Units.map (resFieldStarIso (star_star (star w₀))).toMonoidHom
              (f.1 ⟨star (star w₀), _⟩) =
              Units.map (resFieldStarIso (star_star (star w₀))).toMonoidHom
              (g.1 ⟨star (star w₀), _⟩)
            have h_eq_ss : f.1 ⟨star (star w₀), (hTv_star (star w₀)).1 ((hTv_star w₀).1 hw₀)⟩ =
                g.1 ⟨star (star w₀), (hTv_star (star w₀)).1 ((hTv_star w₀).1 hw₀)⟩ := by
              have h_aux : ∀ (z : FinPlace H) (hz : z = w₀) (hz_mem : z ∈ T_v),
                  f.1 ⟨z, hz_mem⟩ = g.1 ⟨z, hz_mem⟩ := by
                rintro z rfl _; exact h0
              exact h_aux (star (star w₀)) (star_star w₀) _
            rw [h_eq_ss]
        · rintro ⟨u, ⟨k, huk⟩⟩
          let f : (w : T_v) → (New.ResField w.1)ˣ := fun ⟨w, hw⟩ ↦
            if hw1 : w = w₀ then
              cast (congrArg (fun t : FinPlace H ↦ (New.ResField t)ˣ) hw1.symm) u
            else
              have hw2 : star w₀ = w := by
                have hm : w ∈ T_v := hw
                rw [hTv_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
                exact (hm.resolve_left hw1).symm
              Units.map (resFieldStarIso hw2).toMonoidHom u
          have hf_w0 : f ⟨w₀, hw₀⟩ = u := by simp [f]
          have hf_p : f ∈ pPrimarySubgroup ((w : T_v) → (New.ResField w.1)ˣ) ℓ := by
            refine ⟨k, funext fun ⟨w, hw⟩ ↦ ?_⟩
            change f ⟨w, hw⟩ ^ (ℓ ^ k) = 1
            dsimp only [f]
            split_ifs with hw1
            · subst hw1; simpa using huk
            · rw [← map_pow, huk, map_one]
          have hf_fix : resUnitsStar H T_v hTv_star f = f := by
            funext ⟨w, hw⟩
            have hw_mem : w = w₀ ∨ w = star w₀ := by
              have hm : w ∈ T_v := hw
              rwa [hTv_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
            rcases hw_mem with hw1 | hw2
            · subst hw1
              rw [hf_w0]
              apply Units.ext
              change resFieldStarIso (star_star w)
                ((f ⟨star w, (hTv_star w).1 hw⟩ : (New.ResField (star w))ˣ) :
                  New.ResField (star w)) = (u : New.ResField w)
              have hval : ((f ⟨star w, (hTv_star w).1 hw⟩ : (New.ResField (star w))ˣ) :
                  New.ResField (star w)) = resFieldStarIso rfl (u : New.ResField w) := by
                simp [f, hsplit]
              rw [hval]
              exact (resFieldStarIso (rfl : star w = star w)).left_inv (u : New.ResField w)
            · subst hw2
              apply Units.ext
              change resFieldStarIso (star_star (star w₀))
                ((f ⟨star (star w₀), _⟩ : (New.ResField (star (star w₀)))ˣ) :
                  New.ResField (star (star w₀))) =
                ((f ⟨star w₀, (hTv_star w₀).1 hw₀⟩ : (New.ResField (star w₀))ˣ) :
                  New.ResField (star w₀))
              have hval_r : ((f ⟨star w₀, (hTv_star w₀).1 hw₀⟩ : (New.ResField (star w₀))ˣ) :
                  New.ResField (star w₀)) = resFieldStarIso rfl (u : New.ResField w₀) := by
                simp [f, hsplit]
              rw [hval_r]
              have h4 : ∀ (z : FinPlace H) (hz : z = w₀) (hz_mem : z ∈ T_v),
                  resFieldStarIso (congrArg star hz)
                    ((f ⟨z, hz_mem⟩ : (New.ResField z)ˣ) : New.ResField z) =
                  resFieldStarIso rfl ((f ⟨w₀, hw₀⟩ : (New.ResField w₀)ˣ) : New.ResField w₀) := by
                rintro z rfl _; rfl
              rw [h4 (star (star w₀)) (star_star w₀) _, hf_w0]
          exact ⟨⟨f, ⟨hf_p, hf_fix⟩⟩, Subtype.ext hf_w0⟩
      rw [Nat.card_congr (Equiv.ofBijective eval0 heval0_bij), card_pPrimarySubgroup ℓ]
      have _ : Fintype (New.ResField w₀) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
        New.card_ResField, hq_eq]
  -- Step 2: combine `hplus` with `|G[ℓ^∞]| = |G[ℓ^∞]⁺| * |G[ℓ^∞]⁻|`.
  have hsplit := card_pPrimarySubgroup_eq_mul_plus_minus ℓ hℓ
    (resUnitsStar H T_v hTv_star) (resUnitsStar_involutive hTv_star)
  rw [hplus, mul_comm, card_pPrimarySubgroup ℓ, natCard_resUnits hTv_fin] at hsplit
  rw [← hsplit]
  have hfac_prod : (∏ w ∈ hTv_fin.toFinset, (w.q - 1)).factorization ℓ =
      ∑ w ∈ hTv_fin.toFinset, (w.q - 1).factorization ℓ := by
    have haux : ∀ s : Finset (FinPlace H),
        (∏ w ∈ s, (w.q - 1)).factorization ℓ = ∑ w ∈ s, (w.q - 1).factorization ℓ := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha,
          Nat.factorization_mul (Nat.sub_ne_zero_of_lt a.one_lt_q)
            (Finset.prod_ne_zero_iff.2 fun w _ ↦ Nat.sub_ne_zero_of_lt w.one_lt_q),
          Finsupp.add_apply, ih]
    exact haux hTv_fin.toFinset
  rw [hfac_prod, Finset.prod_pow_eq_pow_sum]

/-- **Exact odd-`ℓ` minus-part ray-class smoothing cardinality formula (DK Lemma 2.1 (22)–(23)):**
for any CM field `H`, odd prime `ℓ ≠ 2`, and finite set `T⁺ : Finset (FinPlace H⁺)` whose lift
`T_H = {w | w.below H⁺ ∈ T⁺}` has torsion-free `smoothIntUnits H T_H`:
`Nat.card (minusPPart ℓ (starIdeleRayEquiv H T_H _)) * ℓ ^ (torsionOrder H).factorization ℓ * ∏ v ∈ T⁺, ℓ ^ (v.q - 1).factorization ℓ = Nat.card (classGroupMinusPPart H ℓ) * ∏ w ∈ T_H, ℓ ^ (w.q - 1).factorization ℓ`. -/
theorem card_minusPPart_ideleRayClassGroup_mul (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2)
    (Tplus : Finset (FinPlace (maximalRealSubfield H))) :
    let T_H : Set (FinPlace H) := {w | w.below (maximalRealSubfield H) ∈ Tplus}
    have hTH_star : ∀ w, w ∈ T_H ↔ star w ∈ T_H := fun w ↦ by
      simp [T_H, below_maximalRealSubfield_star]
    let hTH_fin : T_H.Finite := by
      have heq : T_H = ⋃ v ∈ (Tplus : Set (FinPlace (maximalRealSubfield H))),
          {w : FinPlace H | w.below (maximalRealSubfield H) = v} := by
        ext w; simp [T_H]
      rw [heq]
      exact Tplus.finite_toSet.biUnion fun v _ ↦ finite_placesAbove_maximalRealSubfield v
    (∀ u ∈ smoothIntUnits H T_H, IsOfFinOrder u → u = 1) →
    Nat.card (minusPPart ℓ (starIdeleRayEquiv H T_H hTH_star)) *
        ℓ ^ (NumberField.Units.torsionOrder H).factorization ℓ *
        (∏ v ∈ Tplus, ℓ ^ (v.q - 1).factorization ℓ) =
      Nat.card (classGroupMinusPPart H ℓ) *
        (∏ w ∈ hTH_fin.toFinset, ℓ ^ (w.q - 1).factorization ℓ) := by
  intro T_H hTH_star hTH_fin hTH_tf
  have _ : Finite T_H := hTH_fin.to_subtype
  have _ : Finite ((w : T_H) → (New.ResField w.1)ˣ) := Pi.finite
  have _ : Finite (New.IdeleRayClassGroup H ∅ T_H) := New.finite_ideleRayClassGroup hTH_fin
  have _ : Finite (New.IdeleRayClassGroup H ∅ ∅) := New.finite_ideleRayClassGroup Set.finite_empty
  have _ : Finite ((𝓞 H)ˣ ⧸ smoothIntUnits H T_H) := by
    rw [← ker_globalUnitReduction T_H]
    exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange (globalUnitReduction H T_H)).toEquiv.symm
  -- Exact sequence 1: `1 → ker(ideleRayToEmpty) → Cl^{T_H}(H) → Cl(H) → 1`.
  let cKer : (ideleRayToEmpty H T_H).ker ≃* (ideleRayToEmpty H T_H).ker :=
    { toFun := fun x ↦ ⟨starIdeleRayEquiv H T_H hTH_star x.1, by
        rw [MonoidHom.mem_ker, ideleRayToEmpty_star, MonoidHom.mem_ker.1 x.2, map_one]⟩
      invFun := fun x ↦ ⟨starIdeleRayEquiv H T_H hTH_star x.1, by
        rw [MonoidHom.mem_ker, ideleRayToEmpty_star, MonoidHom.mem_ker.1 x.2, map_one]⟩
      left_inv := fun x ↦ Subtype.ext (starIdeleRayEquiv_involutive hTH_star x.1)
      right_inv := fun x ↦ Subtype.ext (starIdeleRayEquiv_involutive hTH_star x.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.1 y.1) }
  have hex1 : Nat.card (minusPPart ℓ (starIdeleRayEquiv H T_H hTH_star)) =
      Nat.card (minusPPart ℓ cKer) * Nat.card (minusPPart ℓ (starIdeleClassEquiv H)) :=
    card_minusPPart_of_exact ℓ hℓ cKer (starIdeleRayEquiv H T_H hTH_star) (starIdeleClassEquiv H)
      (starIdeleRayEquiv_involutive hTH_star)
      (ideleRayToEmpty H T_H).ker.subtype (ideleRayToEmpty H T_H)
      Subtype.val_injective (ideleRayToEmpty_surjective T_H)
      (Subgroup.range_subtype _) (fun _ ↦ rfl) (ideleRayToEmpty_star hTH_star)
  -- Exact sequence 2: `1 → (𝓞 H)ˣ / smoothIntUnits → ∏_{T_H} (ResField w)ˣ → ker(ideleRayToEmpty) → 1`.
  let fUnit : ((𝓞 H)ˣ ⧸ smoothIntUnits H T_H) →* ((w : T_H) → (New.ResField w.1)ˣ) :=
    QuotientGroup.lift (smoothIntUnits H T_H) (globalUnitReduction H T_H)
      (fun u hu ↦ by rw [← ker_globalUnitReduction T_H] at hu; exact hu)
  have hfUnit_inj : Function.Injective fUnit := by
    rw [injective_iff_map_eq_one]
    intro x hx
    induction x using QuotientGroup.induction_on with
    | H u =>
      have hu : u ∈ (globalUnitReduction H T_H).ker := hx
      rw [ker_globalUnitReduction] at hu
      exact (QuotientGroup.eq_one_iff u).2 hu
  let gRes : ((w : T_H) → (New.ResField w.1)ˣ) →* (ideleRayToEmpty H T_H).ker :=
    (resUnitsToIdeleRay H T_H hTH_fin).codRestrict (ideleRayToEmpty H T_H).ker (fun f ↦ by
      rw [← range_resUnitsToIdeleRay hTH_fin]; exact ⟨f, rfl⟩)
  have hgRes_surj : Function.Surjective gRes := by
    rintro ⟨y, hy⟩
    rw [← range_resUnitsToIdeleRay hTH_fin] at hy
    obtain ⟨f, rfl⟩ := hy
    exact ⟨f, rfl⟩
  have hfUnit_range : fUnit.range = gRes.ker := by
    ext z
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker, gRes, Subtype.ext_iff,
      MonoidHom.codRestrict_apply, Subgroup.coe_one]
    change (∃ x, fUnit x = z) ↔ z ∈ (resUnitsToIdeleRay H T_H hTH_fin).ker
    rw [ker_resUnitsToIdeleRay hTH_fin, MonoidHom.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      induction x using QuotientGroup.induction_on with
      | H u => exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨QuotientGroup.mk u, rfl⟩
  have hex2 : Nat.card (minusPPart ℓ (resUnitsStar H T_H hTH_star)) =
      Nat.card (minusPPart ℓ (unitStarQuot H T_H hTH_star)) * Nat.card (minusPPart ℓ cKer) :=
    card_minusPPart_of_exact ℓ hℓ (unitStarQuot H T_H hTH_star) (resUnitsStar H T_H hTH_star) cKer
      (resUnitsStar_involutive hTH_star) fUnit gRes hfUnit_inj hgRes_surj hfUnit_range
      (fun x ↦ by
        induction x using QuotientGroup.induction_on with
        | H u => exact globalUnitReduction_star hTH_star u)
      (fun f ↦ Subtype.ext (resUnitsToIdeleRay_star hTH_fin hTH_star f))
  -- Step 3: decompose `resUnitsStar H T_H` as the product of fibers over `v ∈ Tplus`.
  let fiber (v : Tplus) : Set (FinPlace H) := {w | w.below (maximalRealSubfield H) = v.1}
  have hfib_star (v : Tplus) : ∀ w, w ∈ fiber v ↔ star w ∈ fiber v := fun w ↦ by
    simp [fiber, below_maximalRealSubfield_star]
  let eProd : ((w : T_H) → (New.ResField w.1)ˣ) ≃*
      ((v : Tplus) → (w : fiber v) → (New.ResField w.1)ˣ) :=
    { toFun := fun f v w ↦ f ⟨w.1, by simp only [T_H, Set.mem_ofPred_eq]; rw [w.2]; exact v.2⟩
      invFun := fun g w ↦ g ⟨w.1.below (maximalRealSubfield H), w.2⟩ ⟨w.1, rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun g ↦ funext fun v ↦ funext fun w ↦ by
        have hv : (⟨w.1.below (maximalRealSubfield H), by rw [w.2]; exact v.2⟩ : Tplus) = v :=
          Subtype.ext w.2
        have hcast : ∀ (v' : Tplus) (hvv : v' = v) (hw' : w.1 ∈ fiber v'),
            g v' ⟨w.1, hw'⟩ = g v w := by
          rintro v' rfl _; rfl
        exact hcast _ hv rfl
      map_mul' := fun _ _ ↦ rfl }
  have heProd_eq : ∀ f, eProd (resUnitsStar H T_H hTH_star f) =
      MulEquiv.piCongrRight (fun v : Tplus ↦ resUnitsStar H (fiber v) (hfib_star v)) (eProd f) :=
    fun _ ↦ rfl
  have hres_prod : Nat.card (minusPPart ℓ (resUnitsStar H T_H hTH_star)) =
      ∏ v : Tplus, Nat.card (minusPPart ℓ (resUnitsStar H (fiber v) (hfib_star v))) := by
    rw [card_minusPPart_congr ℓ _ _ eProd heProd_eq, card_minusPPart_pi]
  have hres_mul : Nat.card (minusPPart ℓ (resUnitsStar H T_H hTH_star)) *
        (∏ v ∈ Tplus, ℓ ^ (v.q - 1).factorization ℓ) =
      ∏ w ∈ hTH_fin.toFinset, ℓ ^ (w.q - 1).factorization ℓ := by
    rw [hres_prod]
    have h1 : (∏ v : Tplus, Nat.card (minusPPart ℓ (resUnitsStar H (fiber v) (hfib_star v)))) *
        (∏ v ∈ Tplus, ℓ ^ (v.q - 1).factorization ℓ) =
        ∏ v ∈ Tplus.attach, (Nat.card (minusPPart ℓ (resUnitsStar H (fiber v) (hfib_star v))) *
          ℓ ^ (v.1.q - 1).factorization ℓ) := by
      rw [Finset.prod_mul_distrib]
      congr 1
      · exact (Finset.prod_attach _ (fun v : FinPlace (maximalRealSubfield H) ↦
          ℓ ^ (v.q - 1).factorization ℓ)).symm
    rw [h1]
    have h2 : ∀ v : Tplus, Nat.card (minusPPart ℓ (resUnitsStar H (fiber v) (hfib_star v))) *
        ℓ ^ (v.1.q - 1).factorization ℓ =
        ∏ w ∈ (finite_placesAbove_maximalRealSubfield v.1).toFinset,
          ℓ ^ (w.q - 1).factorization ℓ := fun v ↦
      card_minusPPart_resUnits_fiber ℓ hℓ v.1
    simp_rw [h2]
    have hdisj : Set.PairwiseDisjoint (Tplus.attach : Set Tplus)
        (fun v ↦ (finite_placesAbove_maximalRealSubfield v.1).toFinset) := by
      intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      have h1' : w.below (maximalRealSubfield H) = v₁.1 := (Set.Finite.mem_toFinset _).1 hw₁
      have h2' : w.below (maximalRealSubfield H) = v₂.1 := (Set.Finite.mem_toFinset _).1 hw₂
      exact hne (Subtype.ext (h1'.symm.trans h2'))
    rw [← Finset.prod_biUnion hdisj]
    congr 1
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, T_H]
    exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ v.2, fun hw ↦ ⟨⟨w.below (maximalRealSubfield H), hw⟩, rfl⟩⟩
  have hcl_eq : minusPPart ℓ (starIdeleClassEquiv H) = classGroupMinusPPart H ℓ := rfl
  have hunit := card_minusPPart_unitQuot_eq_torsion ℓ hℓ hTH_star hTH_tf
  calc Nat.card (minusPPart ℓ (starIdeleRayEquiv H T_H hTH_star)) *
          ℓ ^ (NumberField.Units.torsionOrder H).factorization ℓ *
          (∏ v ∈ Tplus, ℓ ^ (v.q - 1).factorization ℓ)
      = (Nat.card (minusPPart ℓ cKer) * Nat.card (classGroupMinusPPart H ℓ)) *
          Nat.card (minusPPart ℓ (unitStarQuot H T_H hTH_star)) *
          (∏ v ∈ Tplus, ℓ ^ (v.q - 1).factorization ℓ) := by rw [hex1, hcl_eq, hunit]
    _ = Nat.card (classGroupMinusPPart H ℓ) *
          ((Nat.card (minusPPart ℓ (unitStarQuot H T_H hTH_star)) * Nat.card (minusPPart ℓ cKer)) *
            (∏ v ∈ Tplus, ℓ ^ (v.q - 1).factorization ℓ)) := by ring
    _ = Nat.card (classGroupMinusPPart H ℓ) *
          (∏ w ∈ hTH_fin.toFinset, ℓ ^ (w.q - 1).factorization ℓ) := by rw [← hex2, hres_mul]

end CMRayClassSmoothing

/-! ## Part 4: Smoothed analytic class number formula for odd-`ℓ` minus ray class groups -/

section SmoothedAnalyticClassNumberRayClass

private lemma q_eq_of_below_eq {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L] {w₁ w₂ : FinPlace L} (h : w₁.below F = w₂.below F) :
    w₁.q = w₂.q := by
  obtain ⟨σ, hσ⟩ := FinPlace.exists_gal_comap_eq (K := F) (L := L) h
  have heq : (w₁.comap σ.toRingHom).q = w₁.q := by
    rw [FinPlace.q, FinPlace.q, Ideal.absNorm_apply, Ideal.absNorm_apply]
    let f : 𝓞 L ≃+* 𝓞 L :=
      { toFun := RingOfIntegers.mapRingHom σ.toRingHom
        invFun := RingOfIntegers.mapRingHom σ.symm.toRingHom
        left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
        right_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply x.1)
        map_mul' := map_mul _
        map_add' := map_add _ }
    have hmap : Ideal.map f.toRingHom (w₁.comap σ.toRingHom).asIdeal = w₁.asIdeal := by
      ext y
      rw [Ideal.mem_map_iff_of_surjective f.toRingHom f.surjective]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
        change f (f.symm y) ∈ w₁.asIdeal
        rwa [f.apply_symm_apply]
    exact Nat.card_congr (Ideal.quotientEquiv (w₁.comap σ.toRingHom).asIdeal w₁.asIdeal f hmap.symm).toEquiv
  rw [← hσ]
  exact heq.symm

private lemma norm_one_sub_natCast_pow (q f : ℕ) (hq : 1 ≤ q) :
    ‖(1 : ℂ) - (q : ℂ) ^ f‖ = ((q ^ f - 1 : ℕ) : ℝ) := by
  have h1 : 1 ≤ q ^ f := one_le_pow₀ hq
  have heq : (1 : ℂ) - (q : ℂ) ^ f = -(((q ^ f - 1 : ℕ) : ℝ) : ℂ) := by
    rw [Nat.cast_sub h1]
    push_cast
    ring
  rw [heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]

private lemma finite_placesAbove_base {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (v : FinPlace F) :
    {w : FinPlace L | w.below F = v}.Finite := by
  have hmem : (FinPlace.comap (algebraMap F L) ⁻¹' {v})ᶜ ∈ Filter.cofinite := by
    simpa [Set.preimage_compl] using
      New.tendsto_place_comap_cofinite (algebraMap F L)
        (Set.finite_singleton v).compl_mem_cofinite
  have hfin := Filter.mem_cofinite.1 hmem
  rwa [compl_compl] at hfin

private lemma finite_placesAbove_finset {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (T : Finset (FinPlace F)) :
    {w : FinPlace L | w.below F ∈ T}.Finite := by
  have heq : {w : FinPlace L | w.below F ∈ T} =
      ⋃ v ∈ (T : Set (FinPlace F)), {w : FinPlace L | w.below F = v} := by
    ext w; simp
  rw [heq]
  exact T.finite_toSet.biUnion fun v _ ↦ finite_placesAbove_base v

private lemma prod_sub_one_over_finset {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] [IsGalois F L] (T : Finset (FinPlace F))
    (w₀ : FinPlace F → FinPlace L) (hw₀ : ∀ v ∈ T, (w₀ v).below F = v) :
    ∏ w ∈ (finite_placesAbove_finset (L := L) T).toFinset, (w.q - 1) =
      ∏ v ∈ T, (v.q ^ (w₀ v).asIdeal.inertiaDeg (𝓞 F) - 1) ^
        {u : FinPlace L | u.below F = v}.ncard := by
  have hdisj : Set.PairwiseDisjoint (T : Set (FinPlace F))
      (fun v ↦ (finite_placesAbove_base (L := L) v).toFinset) := by
    intro v₁ _ v₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have h1 : w.below F = v₁ := (Set.Finite.mem_toFinset _).1 hw₁
    have h2 : w.below F = v₂ := (Set.Finite.mem_toFinset _).1 hw₂
    exact hne (h1.symm.trans h2)
  have hunion : (finite_placesAbove_finset (L := L) T).toFinset =
      T.biUnion (fun v ↦ (finite_placesAbove_base (L := L) v).toFinset) := by
    ext w
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_biUnion]
    exact ⟨fun hw ↦ ⟨w.below F, hw, rfl⟩, fun ⟨v, hv, hbv⟩ ↦ hbv ▸ hv⟩
  rw [hunion, Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hconst : ∀ w ∈ (finite_placesAbove_base (L := L) v).toFinset,
      w.q - 1 = v.q ^ (w₀ v).asIdeal.inertiaDeg (𝓞 F) - 1 := fun w hw ↦ by
    have hbw : w.below F = v := (Set.Finite.mem_toFinset _).1 hw
    have hq : w.q = (w₀ v).q := q_eq_of_below_eq (F := F) (hbw.trans (hw₀ v hv).symm)
    rw [hq, q_eq_pow_inertiaDeg_below (F := F) (w₀ v), hw₀ v hv]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  congr 1
  rw [Set.ncard_eq_toFinset_card _ (finite_placesAbove_base (L := L) v)]

private lemma pow_factorization_prod_nat (ℓ : ℕ) [Fact ℓ.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    ℓ ^ (∏ i ∈ s, f i).factorization ℓ = ∏ i ∈ s, ℓ ^ (f i).factorization ℓ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : (∏ i ∈ s, f i) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.factorization_mul ha0 hs0,
      Finsupp.add_apply, pow_add, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- **End-to-end smoothed abelian CM analytic class number formula for odd-`ℓ` minus ray class
groups (DK Lemma 2.1 (22)–(23)):**
for any abelian CM extension `H / F` (`U, c, U_plus, hU_plus`), finite set `T` of unramified primes
of `F` whose lift `T_H = {w : FinPlace H | w.below F ∈ T}` has torsion-free `smoothIntUnits H T_H`,
odd prime `ℓ ≠ 2`, and `n : ℕ` with
`‖∏_{ψ odd} (∏_{v ∈ T} (1 - χ_ψ(v) v.q)) L_F(0, ψ)‖ = n`:
the factors `w_H` and `∏_{w | T} (N w - 1) / ∏_{u | T} (N u - 1)` cancel identically against
`AbelianClassNumberMinus.smoothed_prod_odd_artinHeckeL_zero_mul_eq` and
`card_minusPPart_ideleRayClassGroup_mul`, yielding
`ℓ ^ n.factorization ℓ = Nat.card (minusPPart ℓ (starIdeleRayEquiv H T_H _))`. -/
theorem pow_factorization_smoothed_odd_L_zero_eq_card_minusPPart_ideleRayClassGroup
    {F H : Type} [Field F] [New.EmbeddedNumberField F]
    [Field H] [New.EmbeddedNumberField H] [IsCMField H]
    [Algebra F H] [IsScalarTower F H New.Ω] [IsGalois F H]
    [Algebra F (maximalRealSubfield H)] [IsScalarTower F (maximalRealSubfield H) H]
    [IsScalarTower F (maximalRealSubfield H) New.Ω] [IsGalois F (maximalRealSubfield H)]
    (U : OpenSubgroup Gal(New.Ω / F)) [U.toSubgroup.Normal] [New.IsProGalois U.toSubgroup H New.Ω]
    [IsMulCommutative (Gal(New.Ω / F) ⧸ U.toSubgroup)]
    (c : Gal(New.Ω / F) ⧸ U.toSubgroup)
    (U_plus : OpenSubgroup Gal(New.Ω / F)) [U_plus.toSubgroup.Normal]
    [New.IsProGalois U_plus.toSubgroup (maximalRealSubfield H) New.Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    (T : Finset (New.FinPlace F))
    (hT_unr : ∀ v ∈ T, New.inertiaGroup Gal(New.Ω / F) (New.placeOver v) ≤ U.toSubgroup) :
    let T_H : Set (FinPlace H) := {w | w.below F ∈ T}
    have hTH_star : ∀ w, w ∈ T_H ↔ star w ∈ T_H := fun w ↦ by
      have hbelow (u : FinPlace H) : u.below F = (u.below (maximalRealSubfield H)).below F :=
        HeightOneSpectrum.ext (by
          ext x
          change RingOfIntegers.mapRingHom (algebraMap F H) x ∈ u.asIdeal ↔
            RingOfIntegers.mapRingHom (algebraMap (maximalRealSubfield H) H)
              (RingOfIntegers.mapRingHom (algebraMap F (maximalRealSubfield H)) x) ∈ u.asIdeal
          have hx : RingOfIntegers.mapRingHom (algebraMap (maximalRealSubfield H) H)
              (RingOfIntegers.mapRingHom (algebraMap F (maximalRealSubfield H)) x) =
              RingOfIntegers.mapRingHom (algebraMap F H) x :=
            Subtype.ext (IsScalarTower.algebraMap_apply F (maximalRealSubfield H) H x.1).symm
          rw [hx])
      simp only [T_H, Set.mem_ofPred_eq, hbelow, below_maximalRealSubfield_star]
    (∀ u ∈ smoothIntUnits H T_H, IsOfFinOrder u → u = 1) →
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (_ : ℓ ≠ 2) {n : ℕ},
      (let _ : Finite (Gal(New.Ω / F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
       let _ : Fintype ((Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
       ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ((∏ v ∈ T, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ = (n : ℝ)) →
      ℓ ^ n.factorization ℓ = Nat.card (minusPPart ℓ (starIdeleRayEquiv H T_H hTH_star)) := by
  intro T_H hTH_star hTH_tf ℓ _ hℓ n hn
  let _ : Finite (Gal(New.Ω / F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
  let _ : Fintype ((Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
  have hℓp : ℓ.Prime := Fact.out
  let Tplus : Finset (FinPlace (maximalRealSubfield H)) :=
    (finite_placesAbove_finset (L := maximalRealSubfield H) T).toFinset
  have hbelow (u : FinPlace H) : u.below F = (u.below (maximalRealSubfield H)).below F :=
    HeightOneSpectrum.ext (by
      ext x
      change RingOfIntegers.mapRingHom (algebraMap F H) x ∈ u.asIdeal ↔
        RingOfIntegers.mapRingHom (algebraMap (maximalRealSubfield H) H)
          (RingOfIntegers.mapRingHom (algebraMap F (maximalRealSubfield H)) x) ∈ u.asIdeal
      have hx : RingOfIntegers.mapRingHom (algebraMap (maximalRealSubfield H) H)
          (RingOfIntegers.mapRingHom (algebraMap F (maximalRealSubfield H)) x) =
          RingOfIntegers.mapRingHom (algebraMap F H) x :=
        Subtype.ext (IsScalarTower.algebraMap_apply F (maximalRealSubfield H) H x.1).symm
      rw [hx])
  have hTH_eq : T_H = {w : FinPlace H | w.below (maximalRealSubfield H) ∈ Tplus} := by
    ext w
    simp [T_H, Tplus, hbelow]
  -- Step 1: obtain the smoothed analytic class number identity and take norms.
  obtain ⟨w₀, w₀p, hw₀, hsmooth⟩ :=
    smoothed_prod_odd_artinHeckeL_zero_mul_eq (F := F) (H := H) U c U_plus hU_plus T hT_unr
  have hnorm := congrArg norm hsmooth
  rw [norm_mul, norm_mul, hn, Complex.norm_real] at hnorm
  have hprod_p : ‖∏ v ∈ T, (1 - (v.q : ℂ) ^ (w₀p v).asIdeal.inertiaDeg (𝓞 F)) ^
      {u : FinPlace (maximalRealSubfield H) | u.below F = v}.ncard‖ =
      ((∏ u ∈ Tplus, (u.q - 1) : ℕ) : ℝ) := by
    rw [norm_prod, prod_sub_one_over_finset (F := F) (L := maximalRealSubfield H) T w₀p
      (fun v hv ↦ (hw₀ v hv).2), Nat.cast_prod]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [norm_pow, norm_one_sub_natCast_pow v.q _ v.one_lt_q.le, Nat.cast_pow]
  have hprod_H : ‖∏ v ∈ T, (1 - (v.q : ℂ) ^ (w₀ v).asIdeal.inertiaDeg (𝓞 F)) ^
      {u : FinPlace H | u.below F = v}.ncard‖ =
      ((∏ w ∈ (finite_placesAbove_finset (L := H) T).toFinset, (w.q - 1) : ℕ) : ℝ) := by
    rw [norm_prod, prod_sub_one_over_finset (F := F) (L := H) T w₀
      (fun v hv ↦ (hw₀ v hv).1), Nat.cast_prod]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [norm_pow, norm_one_sub_natCast_pow v.q _ v.one_lt_q.le, Nat.cast_pow]
  rw [hprod_p, hprod_H] at hnorm
  have hnonneg : 0 ≤ (2 : ℝ) ^ Module.finrank ℚ (maximalRealSubfield H) * (relativeClassNumber H : ℝ) /
      ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ)) := by positivity
  rw [Real.norm_of_nonneg hnonneg] at hnorm
  have hQ0 : (hasseUnitIndex H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hasseUnitIndex_pos H).ne'
  have hw0 : (NumberField.Units.torsionOrder H : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (NumberField.Units.torsionOrder_ne_zero H)
  have hnat_real : ((n * (hasseUnitIndex H * NumberField.Units.torsionOrder H) *
      ∏ u ∈ Tplus, (u.q - 1) : ℕ) : ℝ) =
      (((2 ^ Module.finrank ℚ (maximalRealSubfield H) * relativeClassNumber H) *
        ∏ w ∈ (finite_placesAbove_finset (L := H) T).toFinset, (w.q - 1) : ℕ) : ℝ) := by
    push_cast
    have hmul := congrArg (fun r : ℝ ↦ r * ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ))) hnorm
    field_simp [hQ0, hw0] at hmul
    rw [Nat.cast_prod, Nat.cast_prod] at hmul
    linarith
  have hnat : n * (hasseUnitIndex H * NumberField.Units.torsionOrder H) *
      ∏ u ∈ Tplus, (u.q - 1) =
      (2 ^ Module.finrank ℚ (maximalRealSubfield H) * relativeClassNumber H) *
        ∏ w ∈ (finite_placesAbove_finset (L := H) T).toFinset, (w.q - 1) :=
    Nat.cast_injective hnat_real
  -- Step 2: take `ℓ`-adic parts of both sides of `hnat`.
  have hTp_ne : (∏ u ∈ Tplus, (u.q - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun u _ ↦ Nat.sub_ne_zero_of_lt u.one_lt_q
  have hTH_ne : (∏ w ∈ (finite_placesAbove_finset (L := H) T).toFinset, (w.q - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun w _ ↦ Nat.sub_ne_zero_of_lt w.one_lt_q
  have h2d_ne : 2 ^ Module.finrank ℚ (maximalRealSubfield H) ≠ 0 := pow_ne_zero _ (by decide)
  have hrel_ne : relativeClassNumber H ≠ 0 := (relativeClassNumber_pos H).ne'
  have hrhs_ne : (2 ^ Module.finrank ℚ (maximalRealSubfield H) * relativeClassNumber H) *
      ∏ w ∈ (finite_placesAbove_finset (L := H) T).toFinset, (w.q - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2d_ne hrel_ne) hTH_ne
  have hn_ne : n ≠ 0 := fun h0 ↦ hrhs_ne (by rw [← hnat, h0, zero_mul, zero_mul])
  have hQw_ne : hasseUnitIndex H * NumberField.Units.torsionOrder H ≠ 0 :=
    mul_ne_zero (hasseUnitIndex_pos H).ne' (NumberField.Units.torsionOrder_ne_zero H)
  have h2_fac : (2 : ℕ).factorization ℓ = 0 := by
    rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, ite_eq_right hℓ.symm]
  have h2d_fac : (2 ^ Module.finrank ℚ (maximalRealSubfield H)).factorization ℓ = 0 := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, _root_.smul_eq_mul, h2_fac, mul_zero]
  have hQ_fac : (hasseUnitIndex H).factorization ℓ = 0 := by
    rcases hasseUnitIndex_eq_one_or_two H with h1 | h2
    · simp [h1]
    · rw [h2]; exact h2_fac
  have hfac := congrArg (fun m : ℕ ↦ ℓ ^ m.factorization ℓ) hnat
  rw [Nat.factorization_mul (mul_ne_zero hn_ne hQw_ne) hTp_ne,
    Nat.factorization_mul hn_ne hQw_ne,
    Nat.factorization_mul (hasseUnitIndex_pos H).ne' (NumberField.Units.torsionOrder_ne_zero H),
    Nat.factorization_mul (mul_ne_zero h2d_ne hrel_ne) hTH_ne,
    Nat.factorization_mul h2d_ne hrel_ne] at hfac
  simp only [Finsupp.add_apply, hQ_fac, h2d_fac, zero_add, pow_add] at hfac
  rw [pow_factorization_prod_nat ℓ Tplus _ (fun u _ ↦ Nat.sub_ne_zero_of_lt u.one_lt_q),
    pow_factorization_prod_nat ℓ _ _ (fun w _ ↦ Nat.sub_ne_zero_of_lt w.one_lt_q)] at hfac
  -- Step 3: compare with `card_minusPPart_ideleRayClassGroup_mul` and cancel common nonzero factors.
  have hsmooth_card := card_minusPPart_ideleRayClassGroup_mul (H := H) ℓ hℓ Tplus
    (by intro u hu hfin; exact hTH_tf u (by rwa [hTH_eq]) hfin)
  rw [card_classGroupMinusPPart H ℓ hℓ] at hsmooth_card
  have hfin_eq : (finite_placesAbove_finset (L := H) T).toFinset =
      (by
        have heq : {w : FinPlace H | w.below (maximalRealSubfield H) ∈ Tplus} =
            ⋃ v ∈ (Tplus : Set (FinPlace (maximalRealSubfield H))),
              {w : FinPlace H | w.below (maximalRealSubfield H) = v} := by
          ext w; simp
        rw [heq]
        exact Tplus.finite_toSet.biUnion fun v _ ↦ finite_placesAbove_maximalRealSubfield v :
          {w : FinPlace H | w.below (maximalRealSubfield H) ∈ Tplus}.Finite).toFinset := by
    ext w
    simp [Tplus, hbelow]
  rw [← hfin_eq] at hsmooth_card
  have hcard_eq : Nat.card (minusPPart ℓ (starIdeleRayEquiv H T_H hTH_star)) =
      Nat.card (minusPPart ℓ (starIdeleRayEquiv H {w | w.below (maximalRealSubfield H) ∈ Tplus}
        (fun w ↦ by simp [below_maximalRealSubfield_star]))) := by
    have h_aux : ∀ (S : Set (FinPlace H)) (hS : S = T_H) (hS_star : ∀ w, w ∈ S ↔ star w ∈ S),
        Nat.card (minusPPart ℓ (starIdeleRayEquiv H T_H hTH_star)) =
          Nat.card (minusPPart ℓ (starIdeleRayEquiv H S hS_star)) := by
      rintro S rfl hS_star; rfl
    exact h_aux _ hTH_eq.symm _
  rw [← hcard_eq] at hsmooth_card
  have hmul_eq : ℓ ^ n.factorization ℓ *
        (ℓ ^ (NumberField.Units.torsionOrder H).factorization ℓ *
          ∏ u ∈ Tplus, ℓ ^ (u.q - 1).factorization ℓ) =
      Nat.card (minusPPart ℓ (starIdeleRayEquiv H T_H hTH_star)) *
        (ℓ ^ (NumberField.Units.torsionOrder H).factorization ℓ *
          ∏ u ∈ Tplus, ℓ ^ (u.q - 1).factorization ℓ) := by
    rw [← mul_assoc, hfac, ← hsmooth_card, mul_assoc]
  have hpos : 0 < ℓ ^ (NumberField.Units.torsionOrder H).factorization ℓ *
      ∏ u ∈ Tplus, ℓ ^ (u.q - 1).factorization ℓ :=
    Nat.mul_pos (pow_pos hℓp.pos _) (Finset.prod_pos fun _ _ ↦ pow_pos hℓp.pos _)
  exact Nat.eq_of_mul_eq_mul_right hpos hmul_eq

end SmoothedAnalyticClassNumberRayClass

/-! ## Part 5: Cyclotomic layer `H_b = layerField ℓ E b` specialisation & D1/M6/dual bridges -/

section LayerFieldRaySmoothing

variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E] [IsCMField E]
  [Algebra E New.Ω]

/-- On `H_b = layerField ℓ E b`, `New.OddPart.twistIdeleAut b 1 true` equals complex conjugation
`star` on `(𝔸f H_b)ˣ`. -/
lemma twistIdeleAut_one_true_eq_star (b : ℕ) (a : (𝔸f (New.OddPart.layerField ℓ E b))ˣ) :
    New.OddPart.twistIdeleAut b 1 true a = star a := by
  apply Units.ext
  change New.adeleMap (New.OddPart.twistAutLayerField b 1 true).toRingHom a.val = star a.val
  have hring : (New.OddPart.twistAutLayerField (ℓ := ℓ) (E := E) b 1 true).toRingHom =
      starRingEnd (New.OddPart.layerField ℓ E b) :=
    RingHom.ext (New.OddPart.twistAutLayerField_star b)
  rw [hring]
  rfl

/-- On `H_b = layerField ℓ E b`, `New.OddPart.starRayClassAut` coincides with `starIdeleRayEquiv`. -/
lemma starRayClassAut_eq_starIdeleRayEquiv (b : ℕ)
    {T : Set (FinPlace (New.OddPart.layerField ℓ E b))}
    (hT_twist : ∀ w, w ∈ T ↔ w.comap (New.OddPart.twistAutLayerField b 1 true).toRingHom ∈ T)
    (hT_star : ∀ w, w ∈ T ↔ star w ∈ T) :
    New.OddPart.starRayClassAut (ℓ := ℓ) (E := E) b (New.OddPart.empty_stable_twist b 1 true) hT_twist =
      starIdeleRayEquiv (New.OddPart.layerField ℓ E b) T hT_star := by
  ext x
  induction x using QuotientGroup.induction_on with
  | H a =>
    rw [New.OddPart.twistRayClassAut_mk, starIdeleRayEquiv_mk, twistIdeleAut_one_true_eq_star]

/-- Unconditional torsion-freeness of `smoothIntUnits (layerField ℓ E b) (layerPlacesAbove ℓ E b 𝔮)`
from `DyadicSmoothness.eq_one_of_isOfFinOrder_of_sub_one_mem_layerField`. -/
lemma smoothIntUnits_layerField_torsionFree (b : ℕ)
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : New.OddPart.IsRelSymbol ℓ E η)
    {𝔮 : FinPlace (maximalRealSubfield E)} (hη𝔮 : η 𝔮.asIdeal ≠ 0)
    (hq_char : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r) :
    ∀ u ∈ smoothIntUnits (New.OddPart.layerField ℓ E b) (New.OddPart.layerPlacesAbove ℓ E b 𝔮),
      IsOfFinOrder u → u = 1 := by
  intro u hu hfin
  obtain ⟨wE, hwE⟩ : ∃ wE : FinPlace E, wE.below (maximalRealSubfield E) = 𝔮 :=
    FinPlace.comap_surjective _ 𝔮
  obtain ⟨𝔓, h𝔓E⟩ : ∃ 𝔓 : FinPlace (New.OddPart.layerField ℓ E b), 𝔓.below E = wE :=
    FinPlace.comap_surjective _ wE
  have h𝔓 : (𝔓.below E).below (maximalRealSubfield E) = 𝔮 := by rw [h𝔓E, hwE]
  exact New.OddPart.eq_one_of_isOfFinOrder_of_sub_one_mem_layerField hη hη𝔮 hq_char h𝔓 hfin
    (hu 𝔓 h𝔓)

/-- **Unconditional cyclotomic-layer odd-`ℓ` smoothed analytic class number formula:**
for every odd prime `ℓ ≠ 2`, CM field `E`, layer `b`, `IsRelSymbol ℓ E η`, and smoothing prime `𝔮`
with `η 𝔮 ≠ 0` and residue characteristic `> [E⁺ : ℚ] + 1`, if `n : ℕ` equals the norm of the
`𝔮`-smoothed product of odd Artin–Hecke `L`-values at `s = 0` over `Gal(H_b / E⁺)`, then
`ℓ ^ n.factorization ℓ = Nat.card (minusPPart ℓ (starRayClassAut b ...))`. -/
theorem pow_factorization_smoothed_odd_L_zero_layerField_eq_card_minusPPart (hℓ : ℓ ≠ 2) (b : ℕ)
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : New.OddPart.IsRelSymbol ℓ E η)
    {𝔮 : FinPlace (maximalRealSubfield E)} (hη𝔮 : η 𝔮.asIdeal ≠ 0)
    (hq_char : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)
    {n : ℕ}
    (hn :
      let U := layerPlusSubgroup ℓ E b
      let c := layerPlusConj ℓ E b
      let _ : Finite (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) :=
        U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
      let _ : Fintype ((Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →*
          Multiplicative New.QZ) := Fintype.ofFinite _
      ‖∏ ψ ∈ Finset.univ.filter
          (fun ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ((1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) 𝔮.asIdeal * (𝔮.q : ℂ)) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ = (n : ℝ)) :
    ℓ ^ n.factorization ℓ =
      Nat.card (minusPPart ℓ (New.OddPart.starRayClassAut (ℓ := ℓ) (E := E) b
        (New.OddPart.empty_stable_twist b 1 true)
        (New.OddPart.layerPlacesAbove_stable_twist b 1 true 𝔮))) := by
  let U := layerPlusSubgroup ℓ E b
  let c := layerPlusConj ℓ E b
  let H := New.OddPart.layerField ℓ E b
  have hunr : ∀ v ∈ ({𝔮} : Finset (FinPlace (maximalRealSubfield E))),
      New.inertiaGroup Gal(New.Ω / maximalRealSubfield E) (New.placeOver v) ≤ U.toSubgroup := by
    intro v hv
    rw [Finset.mem_singleton.1 hv]
    exact (layerPlusHom_frob_eq_of_relSymbol hη b (v := 𝔮) hη𝔮).1
  have hT_eq : ({w : FinPlace H | w.below (maximalRealSubfield E) ∈ ({𝔮} : Finset _)}) =
      New.OddPart.layerPlacesAbove ℓ E b 𝔮 := by
    ext w
    simp only [Set.mem_ofPred_eq, Finset.mem_singleton, New.OddPart.layerPlacesAbove]
    have hbel : w.below (maximalRealSubfield E) = (w.below E).below (maximalRealSubfield E) :=
      HeightOneSpectrum.ext (by
        ext x
        change RingOfIntegers.mapRingHom (algebraMap (maximalRealSubfield E) H) x ∈ w.asIdeal ↔
          RingOfIntegers.mapRingHom (algebraMap E H)
            (RingOfIntegers.mapRingHom (algebraMap (maximalRealSubfield E) E) x) ∈ w.asIdeal
        have hx : RingOfIntegers.mapRingHom (algebraMap E H)
            (RingOfIntegers.mapRingHom (algebraMap (maximalRealSubfield E) E) x) =
            RingOfIntegers.mapRingHom (algebraMap (maximalRealSubfield E) H) x :=
          Subtype.ext (IsScalarTower.algebraMap_apply (maximalRealSubfield E) E H x.1).symm
        rw [hx])
    rw [hbel]
    rfl
  have htf := smoothIntUnits_layerField_torsionFree b hη hη𝔮 hq_char
  have hmain := pow_factorization_smoothed_odd_L_zero_eq_card_minusPPart_ideleRayClassGroup
    (F := maximalRealSubfield E) (H := H) U c (layerPlusMaxRealSubgroup ℓ E b) rfl
    {𝔮} hunr (by rwa [hT_eq]) ℓ hℓ (by simpa only [Finset.prod_singleton] using hn)
  have hstar_T : ∀ w, w ∈ New.OddPart.layerPlacesAbove ℓ E b 𝔮 ↔
      star w ∈ New.OddPart.layerPlacesAbove ℓ E b 𝔮 := by
    intro w
    have h1 := New.OddPart.layerPlacesAbove_stable_twist (ℓ := ℓ) (E := E) b 1 true 𝔮 w
    have hcomap : w.comap (New.OddPart.twistAutLayerField b 1 true).toRingHom = star w :=
      HeightOneSpectrum.ext (by
        ext x
        change RingOfIntegers.mapRingHom (New.OddPart.twistAutLayerField b 1 true).toRingHom x ∈ w.asIdeal ↔
          star x ∈ w.asIdeal
        have hx : RingOfIntegers.mapRingHom (New.OddPart.twistAutLayerField b 1 true).toRingHom x =
            star x :=
          Subtype.ext ((New.OddPart.twistAutLayerField_star b x.1).trans (New.coe_star_ringOfIntegers x).symm)
        rw [hx])
    rwa [hcomap] at h1
  have hcard_eq : ∀ (hS_star : ∀ w, w ∈ {w : FinPlace H | w.below (maximalRealSubfield E) ∈ ({𝔮} : Finset _)} ↔
        star w ∈ {w : FinPlace H | w.below (maximalRealSubfield E) ∈ ({𝔮} : Finset _)}),
      Nat.card (minusPPart ℓ (starIdeleRayEquiv H
        {w | w.below (maximalRealSubfield E) ∈ ({𝔮} : Finset _)} hS_star)) =
      Nat.card (minusPPart ℓ (starIdeleRayEquiv H (New.OddPart.layerPlacesAbove ℓ E b 𝔮) hstar_T)) := by
    have h_aux : ∀ (S : Set (FinPlace H)) (hS : S = New.OddPart.layerPlacesAbove ℓ E b 𝔮)
        (hS_star : ∀ w, w ∈ S ↔ star w ∈ S),
        Nat.card (minusPPart ℓ (starIdeleRayEquiv H S hS_star)) =
          Nat.card (minusPPart ℓ (starIdeleRayEquiv H (New.OddPart.layerPlacesAbove ℓ E b 𝔮) hstar_T)) := by
      rintro S rfl hS_star; rfl
    exact fun hS_star ↦ h_aux _ hT_eq hS_star
  rw [hmain, hcard_eq _, ← starRayClassAut_eq_starIdeleRayEquiv b
    (New.OddPart.layerPlacesAbove_stable_twist b 1 true 𝔮) hstar_T]

/-- **Equivariant cardinality match between `IdeleRayClassGroup` and `New.BrumerStark` divisor ray
class group (`D1 ↔ M6`):** for every layer `H_b = layerField ℓ E b` and smoothing prime `𝔮`, the
`ℓ`-primary minus parts under `starRayClassAut` and `brumerStarkRayClassAut` have equal
cardinality. -/
theorem card_minusPPart_brumerStark_eq_card_minusPPart_ideleRay (b : ℕ)
    (𝔮 : FinPlace (maximalRealSubfield E)) :
    let hT := New.OddPart.layerPlacesAbove_stable_twist (ℓ := ℓ) (E := E) b 1 true 𝔮
    Nat.card (minusPPart ℓ (New.OddPart.starRayClassAut (ℓ := ℓ) (E := E) b
      (New.OddPart.empty_stable_twist b 1 true) hT)) =
      Nat.card (minusPPart ℓ
        (AddEquiv.toMultiplicative (New.OddPart.brumerStarkRayClassAut
          (New.OddPart.twistAutLayerField b 1 true) hT))) := by
  intro hT
  let e0 := New.OddPart.ideleRayClassGroupEmptyEquivBrumerStark
    (New.OddPart.finite_layerPlacesAbove (ℓ := ℓ) (E := E) b 𝔮)
  let e : New.IdeleRayClassGroup (New.OddPart.layerField ℓ E b) ∅
        (New.OddPart.layerPlacesAbove ℓ E b 𝔮) ≃*
      Multiplicative (divisorsOff (New.OddPart.layerField ℓ E b)
          (New.OddPart.layerPlacesAbove ℓ E b 𝔮) ⧸
        principalDivisors (New.OddPart.layerField ℓ E b)
          (New.OddPart.layerPlacesAbove ℓ E b 𝔮)) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (e0 (Additive.ofMul x))
      invFun := fun y ↦ Additive.toMul (e0.symm (Multiplicative.toAdd y))
      left_inv := fun x ↦ by simp [e0]
      right_inv := fun y ↦ by simp [e0]
      map_mul' := fun x y ↦ by
        rw [ofMul_mul, map_add, ofAdd_add] }
  refine card_minusPPart_congr ℓ _ _ e fun x ↦ ?_
  change Multiplicative.ofAdd (e0 (Additive.ofMul (New.OddPart.starRayClassAut b
    (New.OddPart.empty_stable_twist b 1 true) hT x))) =
    Multiplicative.ofAdd (New.OddPart.brumerStarkRayClassAut
      (New.OddPart.twistAutLayerField b 1 true) hT (e0 (Additive.ofMul x)))
  congr 1
  exact New.OddPart.ideleRayClassGroupEmptyEquivBrumerStark_twistRayClassAut 1 true
    (New.OddPart.finite_layerPlacesAbove b 𝔮) hT (Additive.ofMul x)

/-- **Pontryagin-dual cardinality equality for `rayClassDualMinus`:** for any odd prime `ℓ ≠ 2`,
finite commutative group `G` with involution `c`, and exponent `B ≥ (Nat.card G).factorization ℓ`,
the anti-invariant homomorphisms `Additive G →+ (Unit → QuotSpan (ℓ ^ B : ℤ_[ℓ]))` have the exact
same cardinality as `minusPPart ℓ c`. -/
theorem card_antiInvHom_quotSpan_eq_card_minusPPart {G : Type*} [CommGroup G] [Finite G]
    (hℓ : ℓ ≠ 2) (c : G ≃* G) (hc : ∀ x, c (c x) = x)
    {B : ℕ} (hB : (Nat.card G).factorization ℓ ≤ B) :
    Nat.card {ψ : Additive G →+ (Unit → New.QuotSpan ((ℓ : ℤ_[ℓ]) ^ B)) |
      ∀ x, ψ (c.toAdditive x) = -ψ x} = Nat.card (minusPPart ℓ c) := by
  have hℓp : ℓ.Prime := Fact.out
  have _ : NeZero (ℓ ^ B) := ⟨pow_ne_zero B hℓp.ne_zero⟩
  let eCoeff : (Unit → New.QuotSpan ((ℓ : ℤ_[ℓ]) ^ B)) ≃+ ZMod (ℓ ^ B) :=
    (AddEquiv.funUnique Unit _).trans
      (((Ideal.quotEquivOfEq (PadicInt.ker_toZModPow B).symm).trans
        (RingHom.quotientKerEquivOfSurjective
          (ZMod.ringHom_surjective (PadicInt.toZModPow B)))).toAddEquiv)
  -- Step 1: transport codomain to `ZMod (ℓ ^ B)`.
  have hstep1 : Nat.card {ψ : Additive G →+ (Unit → New.QuotSpan ((ℓ : ℤ_[ℓ]) ^ B)) |
      ∀ x, ψ (c.toAdditive x) = -ψ x} =
      Nat.card {φ : Additive G →+ ZMod (ℓ ^ B) | ∀ x, φ (c.toAdditive x) = -φ x} := by
    refine Nat.card_congr
      { toFun := fun ⟨ψ, hψ⟩ ↦ ⟨eCoeff.toAddMonoidHom.comp ψ, fun x ↦ by
          change eCoeff (ψ (c.toAdditive x)) = -eCoeff (ψ x)
          rw [hψ x, map_neg]⟩
        invFun := fun ⟨φ, hφ⟩ ↦ ⟨eCoeff.symm.toAddMonoidHom.comp φ, fun x ↦ by
          change eCoeff.symm (φ (c.toAdditive x)) = -eCoeff.symm (φ x)
          rw [hφ x, map_neg]⟩
        left_inv := fun ⟨ψ, _⟩ ↦ Subtype.ext (AddMonoidHom.ext fun x ↦ eCoeff.symm_apply_apply (ψ x))
        right_inv := fun ⟨φ, _⟩ ↦ Subtype.ext (AddMonoidHom.ext fun x ↦ eCoeff.apply_symm_apply (φ x)) }
  rw [hstep1]
  -- Step 2: every anti-invariant `φ : Additive G →+ ZMod (ℓ ^ B)` is uniquely determined by its
  -- restriction to `minusPPart ℓ c`, and every hom `Additive (minusPPart ℓ c) →+ ZMod (ℓ ^ B)` extends!
  let k := (Nat.card G).factorization ℓ
  let m := Nat.card G / ℓ ^ k
  have hGm : ℓ ^ k * m = Nat.card G := Nat.ordProj_mul_ordCompl_eq_self (Nat.card G) ℓ
  have hm_cop : Nat.Coprime ℓ m := Nat.coprime_ordCompl hℓp Nat.card_pos.ne'
  have h2_cop : Nat.Coprime 2 ℓ :=
    (Nat.prime_two.coprime_iff_not_dvd).2 fun hdvd ↦
      hℓ (((Nat.prime_dvd_prime_iff_eq Nat.prime_two hℓp).1 hdvd).symm)
  have h2m_cop : Nat.Coprime (2 * m) (ℓ ^ B) :=
    (h2_cop.mul_left hm_cop.symm).pow_right B
  -- `u : ZMod (ℓ ^ B)` is the inverse of `2 * m` in `ZMod (ℓ ^ B)`.
  have h2m_unit : IsUnit ((2 * m : ℕ) : ZMod (ℓ ^ B)) := (ZMod.isUnit_iff_coprime _ _).2 h2m_cop
  obtain ⟨u, hu⟩ := h2m_unit.exists_left_inv
  let proj : G →* minusPPart ℓ c :=
    { toFun := fun g ↦ ⟨(g * (c g)⁻¹) ^ m, ⟨⟨k, by
        rw [← pow_mul, mul_comm m (ℓ ^ k), hGm]
        have _ : Fintype G := Fintype.ofFinite G
        rw [Nat.card_eq_fintype_card]
        exact pow_card_eq_one⟩, by
        rw [map_pow, map_mul, map_inv, hc, ← inv_pow, mul_inv_rev, inv_inv, mul_comm]⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext (by
        change (x * y * (c (x * y))⁻¹) ^ m = (x * (c x)⁻¹) ^ m * (y * (c y)⁻¹) ^ m
        rw [map_mul, _root_.mul_inv, ← mul_pow]
        congr 1; ac_rfl) }
  have hproj_on_minus (x : minusPPart ℓ c) : (proj x.1).1 = x.1 ^ (2 * m) := by
    change (x.1 * (c x.1)⁻¹) ^ m = x.1 ^ (2 * m)
    rw [x.2.2, inv_inv, ← pow_two, ← pow_mul]
  have hproj_c (g : G) : proj (c g) = (proj g)⁻¹ := by
    apply Subtype.ext
    change (c g * (c (c g))⁻¹) ^ m = ((g * (c g)⁻¹) ^ m)⁻¹
    rw [hc, ← inv_pow, mul_inv_rev, inv_inv, mul_comm]
  let res : {φ : Additive G →+ ZMod (ℓ ^ B) | ∀ x, φ (c.toAdditive x) = -φ x} ≃
      (Additive (minusPPart ℓ c) →+ ZMod (ℓ ^ B)) :=
    { toFun := fun ⟨φ, _⟩ ↦ φ.comp (minusPPart ℓ c).subtype.toAdditive
      invFun := fun ψ ↦
        ⟨{ toFun := fun g ↦ u * ψ (proj.toAdditive g)
           map_zero' := by simp
           map_add' := fun x y ↦ by
             change u * ψ (proj.toAdditive (x + y)) = u * ψ (proj.toAdditive x) + u * ψ (proj.toAdditive y)
             rw [map_add, map_add, mul_add] },
         fun g ↦ by
           change u * ψ (proj.toAdditive (c.toAdditive g)) = -(u * ψ (proj.toAdditive g))
           have hc' : proj.toAdditive (c.toAdditive g) = -(proj.toAdditive g) := hproj_c (Additive.toMul g)
           rw [hc', map_neg, mul_neg]⟩
      left_inv := fun ⟨φ, hφ⟩ ↦ Subtype.ext (AddMonoidHom.ext fun g ↦ by
        change u * φ ((minusPPart ℓ c).subtype.toAdditive (proj.toAdditive g)) = φ g
        have hg : φ ((minusPPart ℓ c).subtype.toAdditive (proj.toAdditive g)) =
            ((2 * m : ℕ) : ZMod (ℓ ^ B)) * φ g := by
          have h1 : (minusPPart ℓ c).subtype.toAdditive (proj.toAdditive g) =
              m • (g - c.toAdditive g) := by
            change Additive.ofMul (((Additive.toMul g) * (c (Additive.toMul g))⁻¹) ^ m) =
              m • (g - c.toAdditive g)
            rw [ofMul_pow, ofMul_mul, ofMul_inv, ← sub_eq_add_neg]
            rfl
          rw [h1, map_nsmul, map_sub, hφ g, sub_neg_eq_add, ← two_nsmul, nsmul_eq_mul,
            nsmul_eq_mul, Nat.cast_mul]
          ring
        rw [hg, ← mul_assoc, hu, one_mul])
      right_inv := fun ψ ↦ AddMonoidHom.ext fun x ↦ by
        change u * ψ (proj.toAdditive ((minusPPart ℓ c).subtype.toAdditive x)) = ψ x
        have hx : proj.toAdditive ((minusPPart ℓ c).subtype.toAdditive x) = (2 * m) • x :=
          Subtype.ext (hproj_on_minus (Additive.toMul x))
        rw [hx, map_nsmul, nsmul_eq_mul, ← mul_assoc, hu, one_mul] }
  rw [Nat.card_congr res]
  -- Step 3: `minusPPart ℓ c` is killed by `ℓ ^ B`, so Pontryagin duality gives `|Hom(M, ZMod (ℓ^B))| = |M|`.
  have hkill : ∀ x : Additive (minusPPart ℓ c), (ℓ ^ B) • x = 0 := fun x ↦ by
    have hdvd : Nat.card (minusPPart ℓ c) ∣ ℓ ^ B := by
      have hsub_dvd : Nat.card (minusPPart ℓ c) ∣ Nat.card (pPrimarySubgroup G ℓ) :=
        Subgroup.card_dvd_of_le fun _ h ↦ h.1
      rw [card_pPrimarySubgroup ℓ] at hsub_dvd
      exact hsub_dvd.trans (pow_dvd_pow ℓ hB)
    obtain ⟨q, hq⟩ := hdvd
    change Additive.ofMul ((Additive.toMul x) ^ (ℓ ^ B)) = Additive.ofMul 1
    congr 1
    rw [hq, pow_mul]
    have _ : Fintype (minusPPart ℓ c) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, pow_card_eq_one, one_pow]
  rw [Nat.card_congr (Equiv.ofBijective _ (New.QZ.bijective_ofZMod_comp hkill)), New.card_hom_QZ]
  exact Nat.card_congr Additive.toMul

/-- **Node D1 cardinality identity on the cyclotomic layer:** for every odd prime `ℓ ≠ 2`, CM field
`E`, layer `b`, smoothing prime `𝔮` not dividing `ℓ`, and `B ≥ (Nat.card (IdeleRayClassGroup H_b ∅ T_H)).factorization ℓ`:
`Nat.card (layerCharsMinus (inertiaAwayFrom_star 𝔮)) = Nat.card (minusPPart ℓ (starRayClassAut b ...))`. -/
theorem card_layerCharsMinus_inertiaAwayFrom_eq_card_minusPPart (hℓ : ℓ ≠ 2) (b B : ℕ)
    {𝔮 : FinPlace (maximalRealSubfield E)}
    (h𝔮 : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal)
    (hB : (Nat.card (New.IdeleRayClassGroup (New.OddPart.layerField ℓ E b) ∅
        (New.OddPart.layerPlacesAbove ℓ E b 𝔮))).factorization ℓ ≤ B) :
    Nat.card (New.OddPart.layerCharsMinus (O := ℤ_[ℓ]) (b := b) (B := B)
        (New.OddPart.inertiaAwayFrom_star 𝔮)) =
      Nat.card (minusPPart ℓ (New.OddPart.starRayClassAut (ℓ := ℓ) (E := E) b
        (New.OddPart.empty_stable_twist b 1 true)
        (New.OddPart.layerPlacesAbove_stable_twist b 1 true 𝔮))) := by
  have _ : Finite (New.IdeleRayClassGroup (New.OddPart.layerField ℓ E b) ∅
      (New.OddPart.layerPlacesAbove ℓ E b 𝔮)) :=
    New.finite_ideleRayClassGroup (New.OddPart.finite_layerPlacesAbove b 𝔮)
  rw [Nat.card_congr (New.OddPart.layerCharsMinus_inertiaAwayFrom_equiv (O := ℤ_[ℓ]) (b := b) (B := B) h𝔮).toEquiv]
  have hstar_T : ∀ w, w ∈ New.OddPart.layerPlacesAbove ℓ E b 𝔮 ↔
      star w ∈ New.OddPart.layerPlacesAbove ℓ E b 𝔮 := by
    intro w
    have h1 := New.OddPart.layerPlacesAbove_stable_twist (ℓ := ℓ) (E := E) b 1 true 𝔮 w
    have hcomap : w.comap (New.OddPart.twistAutLayerField b 1 true).toRingHom = star w :=
      HeightOneSpectrum.ext (by
        ext x
        change RingOfIntegers.mapRingHom (New.OddPart.twistAutLayerField b 1 true).toRingHom x ∈ w.asIdeal ↔
          star x ∈ w.asIdeal
        have hx : RingOfIntegers.mapRingHom (New.OddPart.twistAutLayerField b 1 true).toRingHom x =
            star x :=
          Subtype.ext ((New.OddPart.twistAutLayerField_star b x.1).trans (New.coe_star_ringOfIntegers x).symm)
        rw [hx])
    rwa [hcomap] at h1
  have hc_inv : ∀ x, New.OddPart.starRayClassAut (ℓ := ℓ) (E := E) b
      (New.OddPart.empty_stable_twist b 1 true)
      (New.OddPart.layerPlacesAbove_stable_twist b 1 true 𝔮)
      (New.OddPart.starRayClassAut (ℓ := ℓ) (E := E) b
        (New.OddPart.empty_stable_twist b 1 true)
        (New.OddPart.layerPlacesAbove_stable_twist b 1 true 𝔮) x) = x := by
    intro x
    rw [starRayClassAut_eq_starIdeleRayEquiv b _ hstar_T]
    exact starIdeleRayEquiv_involutive hstar_T x
  exact card_antiInvHom_quotSpan_eq_card_minusPPart hℓ _ hc_inv hB

end LayerFieldRaySmoothing

end New.BrumerStark
