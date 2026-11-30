import Lib.General.Algebra.LengthOverFiniteFree
import Lib.Tate.LocalAtPlace
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import New.Congruences.BrumerStark.AbelianClassNumberMinus
import New.Congruences.BrumerStark.CharacterGroupRing

/-!
# Brumer–Stark Node H5: `(S, T)`-Ray Regulators and DKSW Lemma 2.12–2.13 Smoothed Class Number Formula

This file completes the `(S, T)`-ray class number, `S`-unit regulator, and `p`-adic character-index
layer of Brumer–Stark Node `H5` (`#1823`, Dasgupta–Kakde–Silliman–Wang `arXiv:2310.16399` §2.5 &
Lemmas 2.12–2.13, Dasgupta–Kakde *Ann. of Math.* 197 (2023) §5 & Lemma 2.1 (22)–(23)):

1. **Exact `(∅, T)`-ray class number and `S`-localization kernel index (for EVERY number field `L`):**
   * `New.BrumerStark.raySUnits`: global `(S, T)`-units `(rayIdeleSubgroup L S T).comap principalIdele`
     (matching `CMRayRegulator.raySUnits` verbatim).
   * `New.BrumerStark.card_ideleRayClassGroup_empty_mul_relIndex`:
     `Nat.card (IdeleRayClassGroup L ∅ T) * (raySUnits L ∅ T).relIndex (raySUnits L ∅ ∅) =`
     `  classNumber L * ∏ w ∈ hT.toFinset, (w.q - 1)`.
   * `New.BrumerStark.card_ideleRayClassGroup_mul_ordS_index`:
     `Nat.card (IdeleRayClassGroup L S T) * (ordSHom L S T hS).range.index =`
     `  Nat.card (IdeleRayClassGroup L ∅ T)`.
2. **Dirichlet `(S, T)`-unit basis, nonvanishing `logMinor`, and exact `(S, T)`-regulator formula:**
   * `New.BrumerStark.placeLog` & `New.BrumerStark.logMinor` (definitionally identical to
     `CMRayRegulator.{placeLog, logMinor}`).
   * `New.BrumerStark.exists_basis_raySUnits`: any torsion-free `raySUnits L S T` is free abelian
     of rank `#S + #InfinitePlace L - 1`.
   * `New.BrumerStark.logMinor_ne_zero_of_basis` & `card_ideleRayClassGroup_mul_abs_logMinor_eq`:
     for ANY `ℤ`-basis `b` of `Additive (raySUnits L S T)`, `logMinor id b ≠ 0` and
     `Nat.card (IdeleRayClassGroup L S T) * |logMinor id b| =`
     `  (classNumber L * regulator L / torsionOrder L) * (∏ w ∈ T, (w.q - 1)) * (∏ w ∈ S, log w.q)`.
3. **Complete DKSW Lemma 2.12–2.13 analytic-to-algebraic smoothed & `Σ_c`-depleted class number
   formula (for EVERY finite abelian CM extension `H / F` and ALL ramified-or-inert `c`-fixed places
   `Σ_c`, including wildly ramified dyadic places `v ∣ 2`):**
   * Discharges BOTH `hreg` and `hformula` of `CMRayRegulator.cm_cone_card_of_smoothed_class_formula`
     unconditionally!

## Next consumers

* `New.Congruences.BrumerStark.RibetIndexMinus` — directly feeds `CMRayRegulator`, `DyadicLayerIndex`,
  `RayClassSmoothingIndex`, and `ERH.DKRibet.RibetIndexComparison` (`CofinalRibetDeterminant.lean`).
* `New.BrumerStark.CMRay.cm_cone_card_of_smoothed_class_formula` (`CMRayRegulator.lean`, `erh-2`)
  and `New.Congruences.BrumerStark.DyadicLayerIndex` — feeding DKSW Lemma 2.12–2.13 for
  `ERH.DKSWAtTwoInput` (`OddClasses.lean`).
-/

noncomputable section

open Finset IsDedekindDomain Matrix Module NumberField Real Subgroup
open scoped Classical NumberField

namespace New.BrumerStark

/-! ### 1. Exact `(∅, T)`-ray class number and `S`-localization kernel index -/

section RayClassIndex

variable (L : Type*) [Field L] [NumberField L]

/-- Global `S`-units congruent to `1` modulo every prime in `T` (definitionally identical to
`CMRayRegulator.raySUnits`). -/
abbrev raySUnits (S T : Set (New.FinPlace L)) : Subgroup Lˣ :=
  (New.rayIdeleSubgroup L S T).comap New.principalIdele

/-- The canonical isomorphism `(𝓞 L)ˣ ≃* raySUnits L ∅ ∅`. -/
def unitsEquivRaySUnitsEmpty : (𝓞 L)ˣ ≃* raySUnits L ∅ ∅ := by
  refine MulEquiv.ofBijective
    ((Units.map (algebraMap (𝓞 L) L).toMonoidHom).codRestrict (raySUnits L ∅ ∅) fun u ↦ ?_)
    ⟨?_, ?_⟩
  · refine ⟨fun _ h ↦ False.elim h, fun w _ ↦ ?_⟩
    have hval : Valued.v (((New.principalIdele (Units.map (algebraMap (𝓞 L) L).toMonoidHom u)).val w :
        New.LocField w)) = w.valuation L ((u : 𝓞 L) : L) :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _
    rw [hval]
    have hle : w.valuation L ((u : 𝓞 L) : L) ≤ 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap]
      exact w.intValuation_le_one (u : 𝓞 L)
    have hinv_le : w.valuation L (((u⁻¹ : (𝓞 L)ˣ) : 𝓞 L) : L) ≤ 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap]
      exact w.intValuation_le_one ((u⁻¹ : (𝓞 L)ˣ) : 𝓞 L)
    have hprod : w.valuation L ((u : 𝓞 L) : L) * w.valuation L (((u⁻¹ : (𝓞 L)ˣ) : 𝓞 L) : L) = 1 := by
      rw [← map_mul]
      have h1 : ((u : 𝓞 L) : L) * (((u⁻¹ : (𝓞 L)ˣ) : 𝓞 L) : L) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [h1, map_one]
    refine le_antisymm hle ?_
    by_contra hlt
    push Not at hlt
    have : w.valuation L ((u : 𝓞 L) : L) * w.valuation L (((u⁻¹ : (𝓞 L)ˣ) : 𝓞 L) : L) < 1 * 1 :=
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt hinv_le zero_le zero_lt_one
    rw [hprod, one_mul] at this
    exact lt_irrefl 1 this
  · intro u₁ u₂ h
    have hval : ((u₁ : 𝓞 L) : L) = ((u₂ : 𝓞 L) : L) :=
      congrArg (fun x : raySUnits L ∅ ∅ ↦ (x.1 : L)) h
    exact Units.ext (Subtype.ext hval)
  · rintro ⟨x, hx⟩
    have hx_int : IsIntegral ℤ (x : L) := by
      refine (IsIntegralClosure.isIntegral_iff (A := 𝓞 L)).2 ?_
      refine HeightOneSpectrum.mem_integers_of_valuation_le_one L (x : L) fun w ↦ ?_
      have h1 : w.valuation L (x : L) = 1 := by
        rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (x : L)]
        exact hx.2 w (by simp)
      exact h1.le
    have hxinv_int : IsIntegral ℤ ((x⁻¹ : Lˣ) : L) := by
      have hxinv : x⁻¹ ∈ raySUnits L ∅ ∅ := inv_mem hx
      refine (IsIntegralClosure.isIntegral_iff (A := 𝓞 L)).2 ?_
      refine HeightOneSpectrum.mem_integers_of_valuation_le_one L ((x⁻¹ : Lˣ) : L) fun w ↦ ?_
      have h1 : w.valuation L ((x⁻¹ : Lˣ) : L) = 1 := by
        rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w ((x⁻¹ : Lˣ) : L)]
        exact hxinv.2 w (by simp)
      exact h1.le
    let u : (𝓞 L)ˣ :=
      { val := ⟨(x : L), hx_int⟩
        inv := ⟨((x⁻¹ : Lˣ) : L), hxinv_int⟩
        val_inv := Subtype.ext (Units.mul_inv x)
        inv_val := Subtype.ext (Units.inv_mul x) }
    exact ⟨u, Subtype.ext (Units.ext rfl)⟩

/-- Subgroup of local units `{u : (LocField w)ˣ | Valued.v u = 1}`. -/
private def localUnits (w : New.FinPlace L) : Subgroup (New.LocField w)ˣ where
  carrier := {u | Valued.v (u : New.LocField w) = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by change Valued.v ((a : New.LocField w) * (b : New.LocField w)) = 1; rw [map_mul, ha, hb, mul_one]
  inv_mem' {a} ha := by
    have hm : ((a⁻¹ : (New.LocField w)ˣ) : New.LocField w) * (a : New.LocField w) = 1 := Units.inv_mul a
    have hv := congrArg Valued.v hm
    rw [map_mul, ha, mul_one, map_one] at hv
    exact hv

/-- Local residue homomorphism from `localUnits L w` to
`(IsLocalRing.ResidueField (w.adicCompletionIntegers L))ˣ`. -/
private def localUnitToResidue (w : New.FinPlace L) :
    localUnits L w →* (IsLocalRing.ResidueField (w.adicCompletionIntegers L))ˣ :=
  let toInt : localUnits L w →* (w.adicCompletionIntegers L)ˣ :=
    { toFun := fun u ↦
        { val := ⟨(u.1 : New.LocField w), u.2.le⟩
          inv := ⟨((u.1⁻¹ : (New.LocField w)ˣ) : New.LocField w), (inv_mem u.2).le⟩
          val_inv := Subtype.ext (Units.mul_inv u.1)
          inv_val := Subtype.ext (Units.inv_mul u.1) }
      map_one' := Units.ext (Subtype.ext rfl)
      map_mul' := fun _ _ ↦ Units.ext (Subtype.ext rfl) }
  (Units.map (IsLocalRing.residue (w.adicCompletionIntegers L)).toMonoidHom).comp toInt

private lemma mem_maximalIdeal_adicCompletionIntegers_iff (w : New.FinPlace L)
    (a : w.adicCompletionIntegers L) :
    a ∈ IsLocalRing.maximalIdeal (w.adicCompletionIntegers L) ↔
      Valued.v (a : New.LocField w) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  exact ⟨fun hne ↦ lt_of_le_of_ne a.2 hne, fun hlt ↦ ne_of_lt hlt⟩

private lemma localUnitToResidue_eq_one_iff (w : New.FinPlace L) (u : localUnits L w) :
    localUnitToResidue L w u = 1 ↔ Valued.v ((u.1 : New.LocField w) - 1) < 1 := by
  rw [Units.ext_iff]
  change IsLocalRing.residue (w.adicCompletionIntegers L) ⟨(u.1 : New.LocField w), _⟩ = 1 ↔ _
  rw [← sub_eq_zero, ← map_one (IsLocalRing.residue (w.adicCompletionIntegers L)), ← map_sub,
    IsLocalRing.residue_eq_zero_iff]
  exact mem_maximalIdeal_adicCompletionIntegers_iff L w _

private lemma localUnitToResidue_surjective (w : New.FinPlace L) :
    Function.Surjective (localUnitToResidue L w) := by
  intro r
  obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective (r : IsLocalRing.ResidueField (w.adicCompletionIntegers L))
  have ha_notMax : a ∉ IsLocalRing.maximalIdeal (w.adicCompletionIntegers L) := by
    intro hmem
    have h0 := (IsLocalRing.residue_eq_zero_iff a).2 hmem
    rw [ha] at h0
    exact r.ne_zero h0
  have ha_val_le : Valued.v (a : New.LocField w) ≤ 1 := a.2
  have ha_val_not_lt : ¬ Valued.v (a : New.LocField w) < 1 := fun hlt ↦
    ha_notMax ((mem_maximalIdeal_adicCompletionIntegers_iff L w a).2 hlt)
  have ha_val : Valued.v (a : New.LocField w) = 1 :=
    le_antisymm ha_val_le (not_lt.1 ha_val_not_lt)
  have ha_ne : (a : New.LocField w) ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at ha_val
    exact zero_ne_one ha_val
  refine ⟨⟨Units.mk0 (a : New.LocField w) ha_ne, ha_val⟩, Units.ext ?_⟩
  exact ha

/-- For any finite `T : Set (FinPlace L)`,
`Nat.card (rayIdeleSubgroup L ∅ ∅ ⧸ (rayIdeleSubgroup L ∅ T).subgroupOf _) = ∏ w ∈ T, (w.q - 1)`. -/
theorem card_rayIdeleSubgroup_empty_quotient {T : Set (New.FinPlace L)} (hT : T.Finite) :
    Nat.card (New.rayIdeleSubgroup L ∅ ∅ ⧸
        (New.rayIdeleSubgroup L ∅ T).subgroupOf (New.rayIdeleSubgroup L ∅ ∅)) =
      ∏ w ∈ hT.toFinset, (w.q - 1) := by
  let U0 := New.rayIdeleSubgroup L ∅ ∅
  let UT := (New.rayIdeleSubgroup L ∅ T).subgroupOf U0
  let R := ∀ w : hT.toFinset, (IsLocalRing.ResidueField (w.1.adicCompletionIntegers L))ˣ
  have hval0 (u : U0) (w : New.FinPlace L) : Valued.v (New.ideleAt w u.1 : New.LocField w) = 1 :=
    u.2.2 w (by simp)
  let evalW (w : hT.toFinset) : U0 →* localUnits L w.1 :=
    ((New.ideleAt w.1).comp U0.subtype).codRestrict (localUnits L w.1) fun u ↦ hval0 u w.1
  let φ : U0 →* R :=
    MonoidHom.pi fun w : hT.toFinset ↦ (localUnitToResidue L w.1).comp (evalW w)
  have hker : φ.ker = UT := by
    ext u
    rw [MonoidHom.mem_ker, funext_iff]
    constructor
    · intro h
      refine ⟨fun w hw ↦ ?_, fun w _ ↦ hval0 u w⟩
      have hw' : w ∈ hT.toFinset := (Set.Finite.mem_toFinset _).2 hw
      exact (localUnitToResidue_eq_one_iff L w (evalW ⟨w, hw'⟩ u)).1 (h ⟨w, hw'⟩)
    · intro hu w
      exact (localUnitToResidue_eq_one_iff L w.1 (evalW w u)).2
        (hu.1 w.1 ((Set.Finite.mem_toFinset _).1 w.2))
  have hsurj : Function.Surjective φ := by
    intro r
    choose x hx using fun w : hT.toFinset ↦ localUnitToResidue_surjective L w.1 (r w)
    let a : (New.𝔸f L)ˣ := ∏ w : hT.toFinset, New.locIdele w.1 (x w).1
    have ha_mem : a ∈ U0 := Subgroup.prod_mem U0 fun w _ ↦
      New.locIdele_mem_rayIdeleSubgroup_of_notMem (Set.notMem_empty w.1) (x w).2
    refine ⟨⟨a, ha_mem⟩, funext fun w ↦ ?_⟩
    have hat : New.ideleAt w.1 a = (x w).1 := by
      change New.ideleAt w.1 (∏ v : hT.toFinset, New.locIdele v.1 (x v).1) = (x w).1
      rw [map_prod, Finset.prod_eq_single w]
      · exact New.ideleAt_locIdele _ _
      · intro v _ hne
        exact New.ideleAt_locIdele_of_ne (fun h ↦ hne (Subtype.ext h.symm)) _
      · intro h; exact absurd (Finset.mem_univ w) h
    have hsub : evalW w ⟨a, ha_mem⟩ = x w := Subtype.ext hat
    change localUnitToResidue L w.1 (evalW w ⟨a, ha_mem⟩) = r w
    rw [hsub, hx w]
  have hcard_R : Nat.card R = ∏ w ∈ hT.toFinset, (w.q - 1) := by
    rw [Nat.card_pi]
    calc ∏ w : hT.toFinset, Nat.card (IsLocalRing.ResidueField (w.1.adicCompletionIntegers L))ˣ
        = ∏ w : hT.toFinset, (w.1.q - 1) := by
          refine Finset.prod_congr rfl fun w _ ↦ ?_
          let : Fintype (IsLocalRing.ResidueField (w.1.adicCompletionIntegers L)) := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
            GroundTheory.Global.natCard_residueField_adicCompletionIntegers w.1]
      _ = ∏ w ∈ hT.toFinset, (w.q - 1) := Finset.prod_coe_sort hT.toFinset (fun w ↦ w.q - 1)
  change Nat.card (U0 ⧸ UT) = _
  rw [← hker, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv, hcard_R]

/-- **Exact `(∅, T)`-ray class number formula (for EVERY number field `L` and finite `T`):**
`Nat.card (IdeleRayClassGroup L ∅ T) * (raySUnits L ∅ T).relIndex (raySUnits L ∅ ∅) =`
`  classNumber L * ∏ w ∈ hT.toFinset, (w.q - 1)`. -/
theorem card_ideleRayClassGroup_empty_mul_relIndex {T : Set (New.FinPlace L)} (hT : T.Finite) :
    Nat.card (New.IdeleRayClassGroup L ∅ T) * (raySUnits L ∅ T).relIndex (raySUnits L ∅ ∅) =
      NumberField.classNumber L * ∏ w ∈ hT.toFinset, (w.q - 1) := by
  let : Finite (New.IdeleRayClassGroup L ∅ T) := New.finite_ideleRayClassGroup hT
  let : Finite (New.IdeleRayClassGroup L ∅ ∅) := New.finite_ideleRayClassGroup Set.finite_empty
  have hle_U : New.rayIdeleSubgroup L ∅ T ≤ New.rayIdeleSubgroup L ∅ ∅ := by
    intro a ha
    refine ⟨fun _ h ↦ False.elim h, fun w _ ↦ ?_⟩
    by_cases hw : w ∈ T
    · exact New.valued_eq_one_of_sub_one_lt_one (ha.1 w hw)
    · exact ha.2 w (by simpa using hw)
  have hle_J : (New.principalIdele.range ⊔ New.rayIdeleSubgroup L ∅ T) ≤
      (New.principalIdele.range ⊔ New.rayIdeleSubgroup L ∅ ∅) :=
    sup_le_sup_left hle_U _
  let proj : New.IdeleRayClassGroup L ∅ T →* New.IdeleRayClassGroup L ∅ ∅ :=
    QuotientGroup.map _ _ (MonoidHom.id _) hle_J
  have hproj_surj : Function.Surjective proj := by
    intro y; induction y using QuotientGroup.induction_on with | H a => exact ⟨QuotientGroup.mk a, rfl⟩
  have hcard_Cl : Nat.card (New.IdeleRayClassGroup L ∅ ∅) = NumberField.classNumber L := by
    rw [NumberField.classNumber, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (New.ideleRayClassGroupEmptyEmptyEquivClassGroup (K := L)).toEquiv
  have hlag_proj : Nat.card (New.IdeleRayClassGroup L ∅ T) =
      NumberField.classNumber L * Nat.card proj.ker := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup proj.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective proj hproj_surj).toEquiv, hcard_Cl] at h1
    exact h1
  -- Surject `U0 / UT` onto `proj.ker` with kernel isomorphic to `raySUnits L ∅ ∅ / raySUnits L ∅ T`.
  let U0 := New.rayIdeleSubgroup L ∅ ∅
  let UT := (New.rayIdeleSubgroup L ∅ T).subgroupOf U0
  let mkT : (New.𝔸f L)ˣ →* New.IdeleRayClassGroup L ∅ T :=
    QuotientGroup.mk' (New.principalIdele.range ⊔ New.rayIdeleSubgroup L ∅ T)
  let mkUT : U0 →* U0 ⧸ UT := QuotientGroup.mk' UT
  let ψ : U0 →* proj.ker :=
    (mkT.comp U0.subtype).codRestrict proj.ker fun u ↦ by
      rw [MonoidHom.mem_ker]
      change QuotientGroup.mk (s := New.principalIdele.range ⊔ New.rayIdeleSubgroup L ∅ ∅) u.1 = 1
      exact (QuotientGroup.eq_one_iff u.1).2 (Subgroup.mem_sup_right u.2)
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    induction y using QuotientGroup.induction_on with
    | H a =>
      have ha : a ∈ New.principalIdele.range ⊔ U0 := (QuotientGroup.eq_one_iff a).1 hy
      obtain ⟨_, ⟨x, rfl⟩, u, hu, rfl⟩ := Subgroup.mem_sup.1 ha
      refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
      change mkT u = mkT (New.principalIdele x * u)
      have hx1 : mkT (New.principalIdele x) = 1 :=
        (QuotientGroup.eq_one_iff (New.principalIdele x)).2 (Subgroup.mem_sup_left ⟨x, rfl⟩)
      rw [map_mul, hx1, one_mul]
  have hUT_le : UT ≤ ψ.ker := by
    intro u hu
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    exact (QuotientGroup.eq_one_iff u.1).2 (Subgroup.mem_sup_right hu)
  let ψbar : U0 ⧸ UT →* proj.ker := QuotientGroup.lift UT ψ hUT_le
  have hψbar_surj : Function.Surjective ψbar := by
    intro y; obtain ⟨u, rfl⟩ := hψ_surj y; exact ⟨mkUT u, rfl⟩
  have hker_card : Nat.card ψbar.ker = (raySUnits L ∅ T).relIndex (raySUnits L ∅ ∅) := by
    let ι : raySUnits L ∅ ∅ →* ψbar.ker :=
      { toFun := fun x ↦ ⟨mkUT ⟨New.principalIdele x.1, x.2⟩, by
          rw [MonoidHom.mem_ker]
          change ψ ⟨New.principalIdele x.1, x.2⟩ = 1
          rw [Subtype.ext_iff]
          exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left ⟨x.1, rfl⟩)⟩
        map_one' := Subtype.ext (by
          change mkUT ⟨New.principalIdele 1, _⟩ = 1
          have h1 : (⟨New.principalIdele 1, (raySUnits L ∅ ∅).one_mem⟩ : U0) = 1 :=
            Subtype.ext (map_one New.principalIdele)
          rw [h1, map_one])
        map_mul' := fun a b ↦ Subtype.ext (by
          change mkUT ⟨New.principalIdele (a.1 * b.1), _⟩ =
            mkUT ⟨New.principalIdele a.1, a.2⟩ * mkUT ⟨New.principalIdele b.1, b.2⟩
          rw [← map_mul]; congr 1; exact Subtype.ext (map_mul _ _ _)) }
    have hι_surj : Function.Surjective ι := by
      rintro ⟨q, hq⟩
      induction q using QuotientGroup.induction_on with
      | H u =>
        have hu : u.1 ∈ New.principalIdele.range ⊔ New.rayIdeleSubgroup L ∅ T :=
          (QuotientGroup.eq_one_iff u.1).1 (congrArg Subtype.val hq)
        obtain ⟨_, ⟨x, rfl⟩, v, hv, huv⟩ := Subgroup.mem_sup.1 hu
        have hx0 : x ∈ raySUnits L ∅ ∅ := by
          change New.principalIdele x ∈ U0
          have h1 : New.principalIdele x = u.1 * v⁻¹ := by rw [← huv, mul_inv_cancel_right]
          rw [h1]
          exact U0.mul_mem u.2 (U0.inv_mem (hle_U hv))
        refine ⟨⟨x, hx0⟩, Subtype.ext ?_⟩
        change mkUT ⟨New.principalIdele x, hx0⟩ = mkUT u
        rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
        change (New.principalIdele x)⁻¹ * u.1 ∈ New.rayIdeleSubgroup L ∅ T
        rw [← huv, inv_mul_cancel_left]
        exact hv
    have hι_ker : ι.ker = (raySUnits L ∅ T).subgroupOf (raySUnits L ∅ ∅) := by
      ext x
      rw [MonoidHom.mem_ker, Subtype.ext_iff]
      change mkUT ⟨New.principalIdele x.1, x.2⟩ = 1 ↔ _
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      rfl
    change Nat.card ψbar.ker = Nat.card (raySUnits L ∅ ∅ ⧸ (raySUnits L ∅ T).subgroupOf (raySUnits L ∅ ∅))
    rw [← hι_ker]
    exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ι hι_surj).toEquiv).symm
  have hlag_ψbar : Nat.card (U0 ⧸ UT) = Nat.card proj.ker * Nat.card ψbar.ker := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup ψbar.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψbar hψbar_surj).toEquiv] at h1
    exact h1
  rw [hlag_proj, mul_assoc, ← hker_card, ← hlag_ψbar, card_rayIdeleSubgroup_empty_quotient L hT]

/-- The `S`-valuation order homomorphism `Additive (raySUnits L S T) →+ (hS.toFinset → ℤ)`. -/
def ordSHom {S : Set (New.FinPlace L)} (T : Set (New.FinPlace L)) (hS : S.Finite) :
    Additive (raySUnits L S T) →+ (hS.toFinset → ℤ) where
  toFun x w := New.ordAt L w.1 (Additive.ofMul x.toMul.1)
  map_zero' := by ext w; simp
  map_add' x y := by
    ext w
    change New.ordAt L w.1 (Additive.ofMul (x.toMul.1 * y.toMul.1)) =
      New.ordAt L w.1 (Additive.ofMul x.toMul.1) + New.ordAt L w.1 (Additive.ofMul y.toMul.1)
    rw [ofMul_mul, map_add]

lemma ker_ordSHom {S T : Set (New.FinPlace L)} (hS : S.Finite) :
    (ordSHom L T hS).ker =
      ((raySUnits L ∅ T).subgroupOf (raySUnits L S T)).toAddSubgroup := by
  ext x
  rw [AddMonoidHom.mem_ker, funext_iff]
  change (∀ w : hS.toFinset, New.ordAt L w.1 (Additive.ofMul x.toMul.1) = 0) ↔
    x.toMul.1 ∈ raySUnits L ∅ T
  simp only [Subgroup.mem_comap, New.mem_rayIdeleSubgroup, Set.empty_union]
  constructor
  · intro h
    refine ⟨x.toMul.2.1, fun w hwT ↦ ?_⟩
    by_cases hwS : w ∈ S
    · have h0 := h ⟨w, (Set.Finite.mem_toFinset _).2 hwS⟩
      have hval : Valued.v ((New.principalIdele x.toMul.1).val w) =
          w.valuation L (x.toMul.1 : L) := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _
      rw [hval, ← New.exp_neg_ordAt w x.toMul.1, h0, neg_zero, WithZero.exp_zero]
    · exact x.toMul.2.2 w (by simp [hwS, hwT])
  · rintro ⟨_, h2⟩ ⟨w, hw⟩
    by_cases hwT : w ∈ T
    · have h1 := New.valued_eq_one_of_sub_one_lt_one (x.toMul.2.1 w hwT)
      have hval : w.valuation L (x.toMul.1 : L) = 1 := by
        rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (x.toMul.1 : L)]
        exact h1
      simp [New.ordAt, hval]
    · have h1 := h2 w hwT
      have hval : w.valuation L (x.toMul.1 : L) = 1 := by
        rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (x.toMul.1 : L)]
        exact h1
      simp [New.ordAt, hval]

/-- **Exact `S`-localization kernel index (for EVERY number field `L` and disjoint finite `S, T`):**
`Nat.card (IdeleRayClassGroup L S T) * (ordSHom L T hS).range.index = Nat.card (IdeleRayClassGroup L ∅ T)`
and `(ordSHom L T hS).range.index ≠ 0`. -/
theorem card_ideleRayClassGroup_mul_ordS_index {S T : Set (New.FinPlace L)}
    (hS : S.Finite) (hT : T.Finite) (hST : Disjoint S T) :
    Nat.card (New.IdeleRayClassGroup L S T) * (ordSHom L T hS).range.index =
      Nat.card (New.IdeleRayClassGroup L ∅ T) ∧
    (ordSHom L T hS).range.index ≠ 0 := by
  let : Finite (New.IdeleRayClassGroup L ∅ T) := New.finite_ideleRayClassGroup hT
  let : Finite (New.IdeleRayClassGroup L S T) := New.finite_ideleRayClassGroup hT
  have hle_U : New.rayIdeleSubgroup L ∅ T ≤ New.rayIdeleSubgroup L S T :=
    fun a ha ↦ ⟨ha.1, fun w hw ↦ ha.2 w fun hwT ↦ hw (Or.inr (by simpa using hwT))⟩
  let proj : New.IdeleRayClassGroup L ∅ T →* New.IdeleRayClassGroup L S T :=
    QuotientGroup.map _ _ (MonoidHom.id _) (sup_le_sup_left hle_U _)
  have hproj_surj : Function.Surjective proj := by
    intro y; induction y using QuotientGroup.induction_on with | H a => exact ⟨QuotientGroup.mk a, rfl⟩
  let mkT : (New.𝔸f L)ˣ →* New.IdeleRayClassGroup L ∅ T :=
    QuotientGroup.mk' (New.principalIdele.range ⊔ New.rayIdeleSubgroup L ∅ T)
  let δ : (hS.toFinset → ℤ) →+ Additive proj.ker :=
    { toFun := fun n ↦ Additive.ofMul
        ⟨mkT (∏ w : hS.toFinset, New.locIdele w.1 (New.uniformizer w.1) ^ (n w)), by
          rw [MonoidHom.mem_ker]
          change QuotientGroup.mk (s := New.principalIdele.range ⊔ New.rayIdeleSubgroup L S T) _ = 1
          refine (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_right ?_)
          refine Subgroup.prod_mem _ fun w _ ↦ Subgroup.zpow_mem _ ?_ _
          exact New.locIdele_mem_rayIdeleSubgroup_of_mem_left hST
            ((Set.Finite.mem_toFinset _).1 w.2) _⟩
      map_zero' := by
        apply Additive.toMul.injective
        apply Subtype.ext
        change mkT (∏ w : hS.toFinset, New.locIdele w.1 (New.uniformizer w.1) ^ (0 : ℤ)) = 1
        simp [map_one]
      map_add' := fun n₁ n₂ ↦ by
        apply Additive.toMul.injective
        apply Subtype.ext
        change mkT (∏ w : hS.toFinset, New.locIdele w.1 (New.uniformizer w.1) ^ (n₁ w + n₂ w)) =
          mkT _ * mkT _
        rw [← map_mul, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun w _ ↦ _root_.zpow_add _ _ _ }
  have hideleAt_prod_notMem (n : hS.toFinset → ℤ) {w : New.FinPlace L} (hwS : w ∉ S) :
      New.ideleAt w (∏ v : hS.toFinset, New.locIdele v.1 (New.uniformizer v.1) ^ (n v)) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun v _ ↦ ?_
    have hne : w ≠ v.1 := fun h ↦ hwS (h ▸ (Set.Finite.mem_toFinset _).1 v.2)
    rw [map_zpow, New.ideleAt_locIdele_of_ne hne, _root_.one_zpow]
  have hideleAt_prod_mem (n : hS.toFinset → ℤ) (w : hS.toFinset) :
      New.ideleAt w.1 (∏ v : hS.toFinset, New.locIdele v.1 (New.uniformizer v.1) ^ (n v)) =
        New.uniformizer w.1 ^ (n w) := by
    rw [map_prod, Finset.prod_eq_single w]
    · rw [map_zpow, New.ideleAt_locIdele]
    · intro v _ hne
      rw [map_zpow, New.ideleAt_locIdele_of_ne (fun h ↦ hne (Subtype.ext h.symm)), _root_.one_zpow]
    · intro h; exact absurd (Finset.mem_univ w) h
  have hδ_surj : Function.Surjective δ := by
    rintro ⟨y, hy⟩
    induction y using QuotientGroup.induction_on with
    | H a =>
      have ha : a ∈ New.principalIdele.range ⊔ New.rayIdeleSubgroup L S T :=
        (QuotientGroup.eq_one_iff a).1 hy
      obtain ⟨_, ⟨x, rfl⟩, u, hu, rfl⟩ := Subgroup.mem_sup.1 ha
      let n : hS.toFinset → ℤ := fun w ↦ -WithZero.log (Valued.v (u.val w.1))
      let p : (New.𝔸f L)ˣ := ∏ w : hS.toFinset, New.locIdele w.1 (New.uniformizer w.1) ^ (n w)
      refine ⟨n, ?_⟩
      apply Additive.toMul.injective
      apply Subtype.ext
      change mkT p = mkT (New.principalIdele x * u)
      have hx1 : mkT (New.principalIdele x) = 1 :=
        (QuotientGroup.eq_one_iff (New.principalIdele x)).2 (Subgroup.mem_sup_left ⟨x, rfl⟩)
      rw [map_mul, hx1, one_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
      refine Subgroup.mem_sup_right ⟨fun w hwT ↦ ?_, fun w hwT ↦ ?_⟩
      · have hwS : w ∉ S := Set.disjoint_right.1 hST hwT
        have hp1 : New.ideleAt w p = 1 := hideleAt_prod_notMem n hwS
        have hinv1 : ((p⁻¹ : (New.𝔸f L)ˣ).val w : New.LocField w) = 1 := by
          have hm := congrArg (fun z : (New.LocField w)ˣ ↦ (z : New.LocField w)) (map_inv (New.ideleAt w) p)
          rw [hp1, inv_one] at hm
          exact hm
        have h1 : ((p⁻¹ * u : (New.𝔸f L)ˣ).val w : New.LocField w) = u.val w := by
          change (p⁻¹ : (New.𝔸f L)ˣ).val w * u.val w = _
          rw [hinv1, one_mul]
        rw [h1]
        exact hu.1 w hwT
      · by_cases hwS : w ∈ S
        · let w' : hS.toFinset := ⟨w, (Set.Finite.mem_toFinset _).2 hwS⟩
          have hp_w : New.ideleAt w p = New.uniformizer w ^ (n w') := hideleAt_prod_mem n w'
          have hu_ne : (u.val w : New.LocField w) ≠ 0 := by
            have := congrArg (fun z : New.𝔸f L ↦ z w) u.val_inv
            exact left_ne_zero_of_mul_eq_one this
          have hv_u_ne : Valued.v (u.val w) ≠ 0 := (Valuation.ne_zero_iff _).2 hu_ne
          have hv_prod : Valued.v (p.val w) = Valued.v (u.val w) := by
            have hval : (p.val w : New.LocField w) =
                ((New.uniformizer w ^ (n w') : (New.LocField w)ˣ) : New.LocField w) :=
              congrArg Units.val hp_w
            rw [hval, Units.val_zpow_eq_zpow_val, map_zpow₀, New.v_uniformizer, ← WithZero.exp_zsmul]
            simpa [n, w', zsmul_eq_mul] using WithZero.exp_log hv_u_ne
          have hv_inv : Valued.v ((p⁻¹ : (New.𝔸f L)ˣ).val w) = (Valued.v (u.val w))⁻¹ := by
            have hm : (p⁻¹ : (New.𝔸f L)ˣ).val w * p.val w = 1 :=
              congrArg (fun z : New.𝔸f L ↦ z w) (Units.inv_mul p)
            have hv := congrArg Valued.v hm
            rw [map_mul, map_one, hv_prod] at hv
            exact eq_inv_of_mul_eq_one_left hv
          change Valued.v ((p⁻¹ : (New.𝔸f L)ˣ).val w * u.val w) = 1
          rw [map_mul, hv_inv, inv_mul_cancel₀ hv_u_ne]
        · have hp1 : New.ideleAt w p = 1 := hideleAt_prod_notMem n hwS
          have hinv1 : ((p⁻¹ : (New.𝔸f L)ˣ).val w : New.LocField w) = 1 := by
            have hm := congrArg (fun z : (New.LocField w)ˣ ↦ (z : New.LocField w)) (map_inv (New.ideleAt w) p)
            rw [hp1, inv_one] at hm
            exact hm
          change Valued.v ((p⁻¹ : (New.𝔸f L)ˣ).val w * u.val w) = 1
          rw [hinv1, one_mul]
          exact hu.2 w (by intro h; rcases h with hS' | hT' <;> [exact hwS hS'; exact hwT (Or.inr hT')])
  have hδ_ker : δ.ker = (ordSHom L T hS).range := by
    ext n
    rw [AddMonoidHom.mem_ker]
    let p : (New.𝔸f L)ˣ := ∏ w : hS.toFinset, New.locIdele w.1 (New.uniformizer w.1) ^ (n w)
    have hiff : δ n = 0 ↔ mkT p = 1 :=
      ⟨fun h ↦ congrArg (fun z : Additive proj.ker ↦ z.toMul.1) h,
       fun h ↦ Additive.toMul.injective (Subtype.ext h)⟩
    rw [hiff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    constructor
    · intro hmem
      obtain ⟨_, ⟨x, rfl⟩, v, hv, hxv⟩ := Subgroup.mem_sup.1 hmem
      have hx_mem : x ∈ raySUnits L S T := by
        refine ⟨fun w hwT ↦ ?_, fun w hwST ↦ ?_⟩
        · have hwS : w ∉ S := Set.disjoint_right.1 hST hwT
          have hp1 : New.ideleAt w p = 1 := hideleAt_prod_notMem n hwS
          have h1 : (New.principalIdele x).val w = (v⁻¹ : (New.𝔸f L)ˣ).val w := by
            have hmul := congrArg (New.ideleAt w) hxv
            rw [map_mul, hp1] at hmul
            have hinv : New.ideleAt w (New.principalIdele x) = New.ideleAt w v⁻¹ := by
              rw [map_inv]; exact eq_inv_of_mul_eq_one_left hmul
            exact congrArg Units.val hinv
          rw [h1]
          exact (inv_mem hv).1 w hwT
        · have hwS : w ∉ S := fun h ↦ hwST (Or.inl h)
          have hwT : w ∉ T := fun h ↦ hwST (Or.inr h)
          have hp1 : New.ideleAt w p = 1 := hideleAt_prod_notMem n hwS
          have h1 : (New.principalIdele x).val w = (v⁻¹ : (New.𝔸f L)ˣ).val w := by
            have hmul := congrArg (New.ideleAt w) hxv
            rw [map_mul, hp1] at hmul
            have hinv : New.ideleAt w (New.principalIdele x) = New.ideleAt w v⁻¹ := by
              rw [map_inv]; exact eq_inv_of_mul_eq_one_left hmul
            exact congrArg Units.val hinv
          rw [h1]
          exact (inv_mem hv).2 w (by simpa using hwT)
      refine ⟨Additive.ofMul ⟨x, hx_mem⟩, funext fun w ↦ ?_⟩
      have hwT : w.1 ∉ T := Set.disjoint_left.1 hST ((Set.Finite.mem_toFinset _).1 w.2)
      have hv1 : Valued.v (v.val w.1) = 1 := hv.2 w.1 (by simpa using hwT)
      have hp_w : New.ideleAt w.1 p = New.uniformizer w.1 ^ (n w) := hideleAt_prod_mem n w
      have hval := congrArg (fun z : (New.𝔸f L)ˣ ↦ Valued.v (z.val w.1)) hxv
      change Valued.v ((New.principalIdele x).val w.1 * v.val w.1) = Valued.v (p.val w.1) at hval
      have hxval : Valued.v ((New.principalIdele x).val w.1) =
          WithZero.exp (-New.ordAt L w.1 (Additive.ofMul x)) := by
        rw [New.exp_neg_ordAt]
        exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w.1 (x : L)
      rw [map_mul, hv1, mul_one, hxval] at hval
      have hval_rhs : Valued.v (p.val w.1) = WithZero.exp (-n w) := by
        have h1 : (p.val w.1 : New.LocField w.1) =
            ((New.uniformizer w.1 ^ (n w) : (New.LocField w.1)ˣ) : New.LocField w.1) :=
          congrArg Units.val hp_w
        rw [h1, Units.val_zpow_eq_zpow_val, map_zpow₀, New.v_uniformizer, ← WithZero.exp_zsmul]
        simp
      rw [hval_rhs, WithZero.exp_inj, neg_inj] at hval
      exact hval
    · rintro ⟨x, rfl⟩
      have hv_mem : (New.principalIdele x.toMul.1)⁻¹ * p ∈ New.rayIdeleSubgroup L ∅ T := by
        refine ⟨fun w hwT ↦ ?_, fun w hwT ↦ ?_⟩
        · have hwS : w ∉ S := Set.disjoint_right.1 hST hwT
          have hp1 : New.ideleAt w p = 1 := hideleAt_prod_notMem (ordSHom L T hS x) hwS
          have hp_val1 : (p.val w : New.LocField w) = 1 := congrArg Units.val hp1
          have h1 : (((New.principalIdele x.toMul.1)⁻¹ * p).val w : New.LocField w) =
              ((New.principalIdele (x.toMul.1)⁻¹).val w : New.LocField w) := by
            change ((New.principalIdele x.toMul.1)⁻¹).val w * p.val w = _
            rw [hp_val1, mul_one, ← map_inv]
          rw [h1]
          exact (inv_mem x.toMul.2).1 w hwT
        · by_cases hwS : w ∈ S
          · let w' : hS.toFinset := ⟨w, (Set.Finite.mem_toFinset _).2 hwS⟩
            have hp_w : New.ideleAt w p =
                New.uniformizer w ^ (New.ordAt L w (Additive.ofMul x.toMul.1)) :=
              hideleAt_prod_mem (ordSHom L T hS x) w'
            have hval_p : Valued.v (p.val w) =
                WithZero.exp (-New.ordAt L w (Additive.ofMul x.toMul.1)) := by
              have h1 : (p.val w : New.LocField w) =
                  ((New.uniformizer w ^ (New.ordAt L w (Additive.ofMul x.toMul.1)) :
                    (New.LocField w)ˣ) : New.LocField w) := congrArg Units.val hp_w
              rw [h1, Units.val_zpow_eq_zpow_val, map_zpow₀, New.v_uniformizer, ← WithZero.exp_zsmul]
              simp
            have hval_x : Valued.v ((New.principalIdele x.toMul.1).val w) =
                WithZero.exp (-New.ordAt L w (Additive.ofMul x.toMul.1)) := by
              rw [New.exp_neg_ordAt]
              exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _
            have hm : ((New.principalIdele x.toMul.1)⁻¹).val w * (New.principalIdele x.toMul.1).val w = 1 :=
              congrArg (fun z : New.𝔸f L ↦ z w) (Units.inv_mul (New.principalIdele x.toMul.1))
            change Valued.v (((New.principalIdele x.toMul.1)⁻¹).val w * p.val w) = 1
            rw [map_mul, hval_p, ← hval_x, ← map_mul, hm, map_one]
          · have hp1 : New.ideleAt w p = 1 := hideleAt_prod_notMem (ordSHom L T hS x) hwS
            have hp_val1 : (p.val w : New.LocField w) = 1 := congrArg Units.val hp1
            change Valued.v (((New.principalIdele x.toMul.1)⁻¹).val w * p.val w) = 1
            rw [hp_val1, mul_one, ← map_inv]
            exact (inv_mem x.toMul.2).2 w (by intro h; rcases h with hS' | hT' <;> [exact hwS hS'; exact hwT (Or.inr hT')])
      have h_eq : p = New.principalIdele x.toMul.1 * ((New.principalIdele x.toMul.1)⁻¹ * p) := by group
      change p ∈ New.principalIdele.range ⊔ New.rayIdeleSubgroup L ∅ T
      rw [h_eq]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨x.toMul.1, rfl⟩) (Subgroup.mem_sup_right hv_mem)
  have hidx_eq : (ordSHom L T hS).range.index = Nat.card proj.ker := by
    rw [← hδ_ker, AddSubgroup.index]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective δ hδ_surj).toEquiv
  have hlag : Nat.card (New.IdeleRayClassGroup L ∅ T) =
      Nat.card (New.IdeleRayClassGroup L S T) * Nat.card proj.ker := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup proj.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective proj hproj_surj).toEquiv] at h1
    exact h1
  refine ⟨by rw [hidx_eq, ← hlag], ?_⟩
  rw [hidx_eq]
  exact Nat.card_pos.ne'

end RayClassIndex

/-! ### 2. Dirichlet `(S, T)`-unit basis, nonvanishing `logMinor`, and exact `(S, T)`-regulator -/

section SUnitRegulator

variable (L : Type*) [Field L] [NumberField L]

/-- The normalized logarithmic embedding at finite places `S` and infinite places `InfinitePlace L`
(definitionally identical to `CMRayRegulator.placeLog`). -/
def placeLog {S : Set (New.FinPlace L)} :
    S ⊕ NumberField.InfinitePlace L → Lˣ → ℝ
  | .inl v, x => Real.log (NumberField.FinitePlace.equivHeightOneSpectrum.symm v.val (x : L))
  | .inr v, x => (v.mult : ℝ) * Real.log (v (x : L))

/-- The signed logarithm minor on a system of `S`-unit columns (definitionally identical to
`CMRayRegulator.logMinor`). -/
def logMinor {S : Set (New.FinPlace L)} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → S ⊕ NumberField.InfinitePlace L) (x : ι → Lˣ) : ℝ :=
  (Matrix.of fun i j ↦ placeLog L (r i) (x j)).det

lemma placeLog_inl_eq_neg_ordAt_mul_log {S : Set (New.FinPlace L)} (w : S) (x : Lˣ) :
    placeLog L (Sum.inl w) x =
      -(New.ordAt L w.1 (Additive.ofMul x) : ℝ) * Real.log (w.1.q : ℝ) := by
  change Real.log (NumberField.FinitePlace.equivHeightOneSpectrum.symm w.1 (x : L)) = _
  have hval : NumberField.FinitePlace.equivHeightOneSpectrum.symm w.1 (x : L) =
      (w.1.q : ℝ) ^ (-New.ordAt L w.1 (Additive.ofMul x)) := by
    rw [NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply,
      NumberField.FinitePlace.norm_embedding', ← New.exp_neg_ordAt w.1 x,
      WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero w.1) WithZero.exp_ne_zero,
      NNReal.coe_zpow, NNReal.coe_natCast]
    rfl
  rw [hval, Real.log_zpow, Int.cast_neg]

lemma placeLog_mul {S : Set (New.FinPlace L)} (i : S ⊕ NumberField.InfinitePlace L) (x y : Lˣ) :
    placeLog L i (x * y) = placeLog L i x + placeLog L i y := by
  cases i with
  | inl w =>
    rw [placeLog_inl_eq_neg_ordAt_mul_log, placeLog_inl_eq_neg_ordAt_mul_log,
      placeLog_inl_eq_neg_ordAt_mul_log, ofMul_mul, map_add, Int.cast_add]
    ring
  | inr w =>
    dsimp only [placeLog]
    rw [Units.val_mul, map_mul, Real.log_mul (mt (map_eq_zero w).1 x.ne_zero) (mt (map_eq_zero w).1 y.ne_zero)]
    ring

lemma placeLog_one {S : Set (New.FinPlace L)} (i : S ⊕ NumberField.InfinitePlace L) :
    placeLog L i 1 = 0 := by
  cases i with
  | inl w => simp [placeLog_inl_eq_neg_ordAt_mul_log]
  | inr w => simp [placeLog]

/-- `placeLog L i` as an additive homomorphism `Additive Lˣ →+ ℝ`. -/
def placeLogAddHom {S : Set (New.FinPlace L)} (i : S ⊕ NumberField.InfinitePlace L) :
    Additive Lˣ →+ ℝ where
  toFun x := placeLog L i x.toMul
  map_zero' := placeLog_one L i
  map_add' x y := placeLog_mul L i x.toMul y.toMul

/-- Any `u : (𝓞 L)ˣ` satisfies the infinite-place product formula `∑ w, w.mult * log (w u) = 0`. -/
private lemma sum_placeLog_inr_eq_zero_of_unit (u : (𝓞 L)ˣ) :
    ∑ w : NumberField.InfinitePlace L, (w.mult : ℝ) * Real.log (w ((u : 𝓞 L) : L)) = 0 := by
  have hu_ne : ((u : 𝓞 L) : L) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.2 (Units.ne_zero u)
  have hpos (w : NumberField.InfinitePlace L) : 0 < w ((u : 𝓞 L) : L) :=
    lt_of_le_of_ne (AbsoluteValue.nonneg _ _) (Ne.symm (mt (map_eq_zero w).1 hu_ne))
  have hprod_fin : ∏ᶠ v : NumberField.FinitePlace L, v ((u : 𝓞 L) : L) = 1 := by
    refine finprod_eq_one_of_forall_eq_one fun v ↦ ?_
    obtain ⟨w, rfl⟩ := NumberField.FinitePlace.equivHeightOneSpectrum.symm.surjective v
    have hlog := placeLog_inl_eq_neg_ordAt_mul_log L (S := Set.univ) ⟨w, trivial⟩
      (unitsEquivRaySUnitsEmpty L u).1
    have hord : New.ordAt L w (Additive.ofMul (unitsEquivRaySUnitsEmpty L u).1) = 0 := by
      have hv1 : w.valuation L ((u : 𝓞 L) : L) = 1 := by
        rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w ((u : 𝓞 L) : L)]
        exact (unitsEquivRaySUnitsEmpty L u).2.2 w (by simp)
      change -WithZero.log (w.valuation L ((u : 𝓞 L) : L)) = 0
      simp [hv1]
    rw [hord, Int.cast_zero, neg_zero, zero_mul] at hlog
    change Real.log (NumberField.FinitePlace.equivHeightOneSpectrum.symm w ((u : 𝓞 L) : L)) = 0 at hlog
    have hv_pos : 0 < NumberField.FinitePlace.equivHeightOneSpectrum.symm w ((u : 𝓞 L) : L) :=
      lt_of_le_of_ne (AbsoluteValue.nonneg _ _)
        (Ne.symm (mt (map_eq_zero (NumberField.FinitePlace.equivHeightOneSpectrum.symm w)).1 hu_ne))
    exact (Real.log_eq_zero.1 hlog).resolve_left hv_pos.ne' |>.resolve_right (by linarith)
  have hprod_inf : ∏ w : NumberField.InfinitePlace L, w ((u : 𝓞 L) : L) ^ w.mult = 1 := by
    have hpf := NumberField.prod_abs_eq_one hu_ne
    rw [hprod_fin, mul_one] at hpf
    exact hpf
  have hlog_prod : Real.log (∏ w : NumberField.InfinitePlace L, w ((u : 𝓞 L) : L) ^ w.mult) = 0 := by
    rw [hprod_inf, Real.log_one]
  rw [Real.log_prod fun w _ ↦ (pow_pos (hpos w) _).ne'] at hlog_prod
  simpa [Real.log_pow] using hlog_prod

/-- **Exact `(r × r)` regulator minor for Mathlib's fundamental unit system:**
deleting any infinite place `w₀ : InfinitePlace L`, the absolute value of the determinant of the
`(w.mult * log (w (fundSystem L (η j))))` matrix equals `NumberField.Units.regulator L`. -/
theorem abs_det_fundSystem_minor_eq_regulator (w₀ : NumberField.InfinitePlace L)
    (η : {w : NumberField.InfinitePlace L // w ≠ w₀} ≃ Fin (NumberField.Units.rank L)) :
    |(Matrix.of fun (i j : {w : NumberField.InfinitePlace L // w ≠ w₀}) ↦
        (i.1.mult : ℝ) * Real.log (i.1 ((NumberField.Units.fundSystem L (η j) : 𝓞 L) : L))).det| =
      NumberField.Units.regulator L := by
  let M : Matrix (NumberField.InfinitePlace L) (NumberField.InfinitePlace L) ℝ :=
    Matrix.of fun i w ↦
      if hi : i = w₀ then (w.mult : ℝ)
      else (w.mult : ℝ) * Real.log (w ((NumberField.Units.fundSystem L (η ⟨i, hi⟩) : 𝓞 L) : L))
  have h_reg : (Module.finrank ℚ L : ℝ) * NumberField.Units.regulator L = |M.det| :=
    NumberField.Units.finrank_mul_regulator_eq_det L w₀ η
  -- Add every column `w ≠ w₀` into column `w₀`: row `w₀` sums to `[L : ℚ]`, every other row sums to `0`.
  let E : Matrix (NumberField.InfinitePlace L) (NumberField.InfinitePlace L) ℝ :=
    Matrix.of fun w j ↦ if j = w₀ then 1 else if w = j then 1 else 0
  let eSplit : Unit ⊕ {w : NumberField.InfinitePlace L // w ≠ w₀} ≃ NumberField.InfinitePlace L :=
    { toFun := Sum.elim (fun _ ↦ w₀) Subtype.val
      invFun := fun w ↦ if hw : w = w₀ then Sum.inl () else Sum.inr ⟨w, hw⟩
      left_inv := fun o ↦ by cases o with | inl u => cases u; simp | inr w => simp [w.2]
      right_inv := fun w ↦ by by_cases hw : w = w₀ <;> simp [hw] }
  have hE_det : E.det = 1 := by
    rw [← Matrix.det_reindex_self eSplit.symm E]
    have hsub : Matrix.reindex eSplit.symm eSplit.symm E =
        Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 (Matrix.of fun _ _ ↦ 1) 1 := by
      ext a b
      cases a with
      | inl u => cases b with | inl v => cases u; cases v; simp [E, eSplit] | inr j => simp [E, eSplit, j.2, j.2.symm]
      | inr i => cases b with | inl v => simp [E, eSplit] | inr j =>
        simp [E, eSplit, j.2, Matrix.one_apply, Subtype.ext_iff]
    rw [hsub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  let minor : Matrix {w : NumberField.InfinitePlace L // w ≠ w₀}
      {w : NumberField.InfinitePlace L // w ≠ w₀} ℝ :=
    Matrix.of fun i j ↦
      (j.1.mult : ℝ) * Real.log (j.1 ((NumberField.Units.fundSystem L (η i) : 𝓞 L) : L))
  have hME_sub : Matrix.reindex eSplit.symm eSplit.symm (M * E) =
      Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ (Module.finrank ℚ L : ℝ))
        (Matrix.of fun _ j ↦ (j.1.mult : ℝ)) 0 minor := by
    ext a b
    cases a with
    | inl u =>
      cases b with
      | inl v =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.of_apply, eSplit, Equiv.symm_symm, Equiv.coe_fn_mk,
          Sum.elim_inl, M, E, ↓reduceDIte, ↓reduceIte, mul_one]
        exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := L)
      | inr j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
          Matrix.fromBlocks_apply₁₂, Matrix.of_apply, eSplit, Equiv.symm_symm, Equiv.coe_fn_mk,
          Sum.elim_inl, Sum.elim_inr, M, E, ↓reduceDIte, j.2, ↓reduceIte]
        rw [Finset.sum_eq_single j.1]
        · simp
        · intro w _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ j.1) h
    | inr i =>
      cases b with
      | inl v =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.of_apply, eSplit, Equiv.symm_symm,
          Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl, M, E, i.2, ↓reduceDIte, ↓reduceIte, mul_one]
        exact sum_placeLog_inr_eq_zero_of_unit L (NumberField.Units.fundSystem L (η i))
      | inr j =>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
          Matrix.fromBlocks_apply₂₂, Matrix.of_apply, eSplit, Equiv.symm_symm, Equiv.coe_fn_mk,
          Sum.elim_inr, M, E, i.2, j.2, ↓reduceDIte, ↓reduceIte, minor]
        rw [Finset.sum_eq_single j.1]
        · simp
        · intro w _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ j.1) h
  have hM_det : M.det = (Module.finrank ℚ L : ℝ) * minor.det := by
    calc M.det = (M * E).det := by rw [Matrix.det_mul, hE_det, mul_one]
      _ = (Matrix.reindex eSplit.symm eSplit.symm (M * E)).det :=
            (Matrix.det_reindex_self eSplit.symm (M * E)).symm
      _ = (Matrix.of fun (_ _ : Unit) ↦ (Module.finrank ℚ L : ℝ)).det * minor.det := by
            rw [hME_sub, Matrix.det_fromBlocks_zero₂₁]
      _ = (Module.finrank ℚ L : ℝ) * minor.det := by simp
  have hfin_pos : (0 : ℝ) < (Module.finrank ℚ L : ℝ) := Nat.cast_pos.2 Module.finrank_pos
  have h1 : (Module.finrank ℚ L : ℝ) * NumberField.Units.regulator L =
      (Module.finrank ℚ L : ℝ) * |minor.det| := by
    rw [h_reg, hM_det, abs_mul, abs_of_pos hfin_pos]
  have h2 := mul_left_cancel₀ hfin_pos.ne' h1
  rw [h2, ← Matrix.det_transpose]
  rfl

/-- Helper: any finite-index subgroup of `ι → ℤ` (`Fintype ι`) admits a `ℤ`-basis indexed by `ι`
whose matrix in the standard basis has `|det| = A.index`. -/
private lemma exists_basis_of_index_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : AddSubgroup (ι → ℤ)) (hA : A.index ≠ 0) :
    ∃ (b : Module.Basis ι ℤ A),
      ((Matrix.of fun i j ↦ (b j).1 i).det.natAbs : ℕ) = A.index := by
  let S : Submodule ℤ (ι → ℤ) := A.toIntSubmodule
  have hcard_le : Module.finrank ℤ S ≤ Fintype.card ι := by
    simpa [Module.finrank_pi] using Submodule.finrank_le S
  have h_le_card : Fintype.card ι ≤ Module.finrank ℤ S := by
    -- `A.index • (ι → ℤ) ≤ S`, and `A.index ≠ 0` gives an injection `(ι → ℤ) →ₗ[ℤ] S`.
    let mulIdx : (ι → ℤ) →ₗ[ℤ] S :=
      { toFun := fun v ↦ ⟨(A.index : ℤ) • v, by
          change (A.index : ℤ) • v ∈ A
          rw [natCast_zsmul]
          exact AddSubgroup.nsmul_index_mem A v⟩
        map_add' := fun x y ↦ Subtype.ext (smul_add _ _ _)
        map_smul' := fun r x ↦ Subtype.ext (smul_comm _ _ _) }
    have hinj : Function.Injective mulIdx := by
      intro x y hxy
      ext i
      have h1 : (A.index : ℤ) * x i = (A.index : ℤ) * y i :=
        congrFun (congrArg Subtype.val hxy) i
      exact mul_left_cancel₀ (Int.natCast_ne_zero.2 hA) h1
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_pi] using hle
  have hrank : Module.finrank ℤ S = Fintype.card ι := le_antisymm hcard_le h_le_card
  let b0 := Module.Free.chooseBasis ℤ S
  have hcard_idx : Fintype.card (Module.Free.ChooseBasisIndex ℤ S) = Fintype.card ι := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hrank]
  let eIdx : Module.Free.ChooseBasisIndex ℤ S ≃ ι := Fintype.equivOfCardEq hcard_idx
  let b : Module.Basis ι ℤ A := b0.reindex eIdx
  refine ⟨b, ?_⟩
  let bStd : Module.Basis ι ℤ (⊤ : AddSubgroup (ι → ℤ)).toIntSubmodule :=
    (Pi.basisFun ℤ ι).map (LinearEquiv.ofTop (⊤ : Submodule ℤ (ι → ℤ)) rfl).symm
  have hrel := AddSubgroup.relIndex_eq_natAbs_det A ⊤ (le_top : A ≤ ⊤) b bStd
  rw [AddSubgroup.relIndex_top_right] at hrel
  rw [hrel]
  congr 1

/-- **Exact `(∅, T)`-unit basis and regulator formula (for ANY number field `L` and finite `T` with
torsion-free `raySUnits L ∅ T`):**
`Additive (raySUnits L ∅ T)` admits a `ℤ`-basis indexed by `{w : InfinitePlace L // w ≠ w₀}`, and
for EVERY such basis `b₀`,
`|det (placeLog (inr i) (b₀ j))| = ((raySUnits L ∅ T).relIndex (raySUnits L ∅ ∅) / torsionOrder L) * regulator L`. -/
theorem exists_basis_raySUnits_empty_and_det {T : Set (New.FinPlace L)} (hT : T.Finite)
    (htf : ∀ ζ : Lˣ, IsOfFinOrder ζ → ζ ∈ raySUnits L ∅ T → ζ = 1)
    (w₀ : NumberField.InfinitePlace L) :
    Nonempty (Module.Basis {w : NumberField.InfinitePlace L // w ≠ w₀} ℤ
      (Additive (raySUnits L ∅ T))) ∧
    ∀ b₀ : Module.Basis {w : NumberField.InfinitePlace L // w ≠ w₀} ℤ
        (Additive (raySUnits L ∅ T)),
      |(Matrix.of fun (i j : {w : NumberField.InfinitePlace L // w ≠ w₀}) ↦
          placeLog L (S := ∅) (Sum.inr i.1) (b₀ j).toMul.1).det| =
        ((raySUnits L ∅ T).relIndex (raySUnits L ∅ ∅) : ℝ) /
          (NumberField.Units.torsionOrder L : ℝ) * NumberField.Units.regulator L := by
  let r := NumberField.Units.rank L
  have hcard_inf : Fintype.card {w : NumberField.InfinitePlace L // w ≠ w₀} = Fintype.card (Fin r) := by
    simp [r, NumberField.Units.rank, Fintype.card_subtype_compl]
  let η : {w : NumberField.InfinitePlace L // w ≠ w₀} ≃ Fin r := Fintype.equivOfCardEq hcard_inf
  -- Exponent coordinate homomorphism `(𝓞 L)ˣ →+ (Fin r → ℤ)` from Dirichlet's unit theorem.
  choose fL h_repL using fun u : (𝓞 L)ˣ ↦ (NumberField.Units.exist_unique_eq_mul_prod L u).exists
  let tL (u : (𝓞 L)ˣ) : NumberField.Units.torsion L := (fL u).1
  let cL (u : (𝓞 L)ˣ) : Fin r → ℤ := (fL u).2
  have huniq (u : (𝓞 L)ˣ) (ζ₁ ζ₂ : NumberField.Units.torsion L) (a₁ a₂ : Fin r → ℤ)
      (h1 : u = (ζ₁ : (𝓞 L)ˣ) * ∏ j : Fin r, NumberField.Units.fundSystem L j ^ a₁ j)
      (h2 : u = (ζ₂ : (𝓞 L)ˣ) * ∏ j : Fin r, NumberField.Units.fundSystem L j ^ a₂ j) :
      ζ₁ = ζ₂ ∧ a₁ = a₂ := by
    have hu := (NumberField.Units.exist_unique_eq_mul_prod L u).unique
      (y₁ := (ζ₁, a₁)) (y₂ := (ζ₂, a₂)) h1 h2
    exact ⟨congrArg Prod.fst hu, congrArg Prod.snd hu⟩
  let expL : Additive (𝓞 L)ˣ →+ (Fin r → ℤ) :=
    { toFun := fun u ↦ cL u.toMul
      map_zero' := (huniq 1 (tL 1) 1 (cL 1) 0 (h_repL 1) (by simp)).2
      map_add' := fun u₁ u₂ ↦ by
        have h_prod : u₁.toMul * u₂.toMul =
            ((tL u₁.toMul * tL u₂.toMul : NumberField.Units.torsion L) : (𝓞 L)ˣ) *
              ∏ j : Fin r, NumberField.Units.fundSystem L j ^ (cL u₁.toMul j + cL u₂.toMul j) := by
          conv_lhs => rw [h_repL u₁.toMul, h_repL u₂.toMul]
          simp only [Subgroup.coe_mul, _root_.zpow_add, Finset.prod_mul_distrib]
          ac_rfl
        exact (huniq (u₁.toMul * u₂.toMul) (tL (u₁.toMul * u₂.toMul))
          (tL u₁.toMul * tL u₂.toMul) (cL (u₁.toMul * u₂.toMul))
          (cL u₁.toMul + cL u₂.toMul) (h_repL _) h_prod).2 }
  have hexpL_surj : Function.Surjective expL := fun a ↦ by
    let u : (𝓞 L)ˣ := ∏ j : Fin r, NumberField.Units.fundSystem L j ^ a j
    refine ⟨Additive.ofMul u, ?_⟩
    exact (huniq u (tL u) 1 (cL u) a (h_repL u) (by simp [u])).2
  have hexpL_ker : expL.ker = (NumberField.Units.torsion L).toAddSubgroup := by
    ext u
    change expL u = 0 ↔ u.toMul ∈ NumberField.Units.torsion L
    constructor
    · intro hc
      have h0 : cL u.toMul = 0 := hc
      rw [h_repL u.toMul]
      change (tL u.toMul : (𝓞 L)ˣ) * ∏ j : Fin r, NumberField.Units.fundSystem L j ^ cL u.toMul j ∈
        NumberField.Units.torsion L
      rw [h0]
      simp [(tL u.toMul).2]
    · intro hu
      exact (huniq u.toMul (tL u.toMul) ⟨u.toMul, hu⟩ (cL u.toMul) 0 (h_repL u.toMul) (by simp)).2
  -- Transport `raySUnits L ∅ T ≤ raySUnits L ∅ ∅` into `H_T ≤ (𝓞 L)ˣ`.
  have hle_empty : raySUnits L ∅ T ≤ raySUnits L ∅ ∅ := by
    intro x hx
    refine ⟨fun _ h ↦ False.elim h, fun w _ ↦ ?_⟩
    by_cases hw : w ∈ T
    · exact New.valued_eq_one_of_sub_one_lt_one (hx.1 w hw)
    · exact hx.2 w (by simpa using hw)
  let HT : Subgroup (𝓞 L)ˣ :=
    ((raySUnits L ∅ T).subgroupOf (raySUnits L ∅ ∅)).comap (unitsEquivRaySUnitsEmpty L).toMonoidHom
  have hHT_idx : HT.index = (raySUnits L ∅ T).relIndex (raySUnits L ∅ ∅) := by
    let q : (𝓞 L)ˣ →* raySUnits L ∅ ∅ ⧸ (raySUnits L ∅ T).subgroupOf (raySUnits L ∅ ∅) :=
      (QuotientGroup.mk' _).comp (unitsEquivRaySUnitsEmpty L).toMonoidHom
    have hq_surj : Function.Surjective q :=
      (QuotientGroup.mk'_surjective _).comp (unitsEquivRaySUnitsEmpty L).surjective
    have hq_ker : q.ker = HT := by
      ext u
      change QuotientGroup.mk (s := (raySUnits L ∅ T).subgroupOf (raySUnits L ∅ ∅))
          (unitsEquivRaySUnitsEmpty L u) = 1 ↔ u ∈ HT
      rw [QuotientGroup.eq_one_iff]
      rfl
    change Nat.card ((𝓞 L)ˣ ⧸ HT) =
      Nat.card (raySUnits L ∅ ∅ ⧸ (raySUnits L ∅ T).subgroupOf (raySUnits L ∅ ∅))
    rw [← hq_ker]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q hq_surj).toEquiv
  have hHT_idx_pos : 0 < HT.index := by
    have hcard := card_ideleRayClassGroup_empty_mul_relIndex L hT
    have hprod_pos : 0 < ∏ w ∈ hT.toFinset, (w.q - 1) :=
      Finset.prod_pos fun w _ ↦ Nat.sub_pos_of_lt w.one_lt_q
    have hrhs_pos : 0 < NumberField.classNumber L * ∏ w ∈ hT.toFinset, (w.q - 1) :=
      Nat.mul_pos (NumberField.classNumber_pos L) hprod_pos
    rw [hHT_idx]
    exact Nat.pos_of_mul_pos_left (hcard.symm ▸ hrhs_pos)
  -- `HT ∩ torsion L = ⊥` since `raySUnits L ∅ T` is torsion-free!
  have hHT_disj : HT ⊓ NumberField.Units.torsion L = ⊥ := by
    rw [eq_bot_iff]
    intro u ⟨huT, huTor⟩
    rw [Subgroup.mem_bot]
    have hfin : IsOfFinOrder (unitsEquivRaySUnitsEmpty L u).1 := by
      have htor_fin : IsOfFinOrder u := (NumberField.Units.mem_torsion L).1 huTor |> fun _ ↦
        isOfFinOrder_of_finite (⟨u, huTor⟩ : NumberField.Units.torsion L) |> fun h ↦ by
          obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 h
          exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, congrArg Subtype.val hpow⟩
      obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 htor_fin
      exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by
        have := congrArg (fun z : (𝓞 L)ˣ ↦ (unitsEquivRaySUnitsEmpty L z).1) hpow
        simpa [map_pow, map_one] using this⟩
    have h1 : (unitsEquivRaySUnitsEmpty L u).1 = 1 := htf _ hfin huT
    exact (unitsEquivRaySUnitsEmpty L).injective (Subtype.ext h1)
  -- Image `Λ := HT.toAddSubgroup.map expL` has `torsionOrder L * Λ.index = HT.index`.
  let Λ : AddSubgroup (Fin r → ℤ) := HT.toAddSubgroup.map expL
  have hΛ_idx : NumberField.Units.torsionOrder L * Λ.index = HT.index := by
    let Tor : Subgroup (𝓞 L)ˣ := NumberField.Units.torsion L
    have hsup_idx : (HT ⊔ Tor).index = Λ.index := by
      let f : (𝓞 L)ˣ →* Multiplicative ((Fin r → ℤ) ⧸ Λ) :=
        ((QuotientAddGroup.mk' Λ).comp expL).toMultiplicative
      have hf_surj : Function.Surjective f :=
        (QuotientAddGroup.mk'_surjective Λ).comp hexpL_surj
      have hf_ker : f.ker = HT ⊔ Tor := by
        ext u
        rw [MonoidHom.mem_ker]
        change QuotientAddGroup.mk (s := Λ) (expL (Additive.ofMul u)) = 0 ↔ u ∈ HT ⊔ Tor
        rw [QuotientAddGroup.eq_zero_iff]
        constructor
        · rintro ⟨v, hv, hvu⟩
          have hker_mem : Additive.ofMul (v.toMul⁻¹ * u) ∈ expL.ker := by
            rw [AddMonoidHom.mem_ker, ofMul_mul, ofMul_inv, map_add, map_neg, ofMul_toMul, hvu,
              neg_add_cancel]
          rw [hexpL_ker] at hker_mem
          have h1 : u = v.toMul * (v.toMul⁻¹ * u) := by group
          rw [h1]
          exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hv) (Subgroup.mem_sup_right hker_mem)
        · intro hu
          obtain ⟨v, hv, t, ht, rfl⟩ := Subgroup.mem_sup.1 hu
          refine ⟨Additive.ofMul v, hv, ?_⟩
          have ht0 : expL (Additive.ofMul t) = 0 := by rw [← AddMonoidHom.mem_ker, hexpL_ker]; exact ht
          rw [ofMul_mul, map_add, ht0, add_zero]
      change Nat.card ((𝓞 L)ˣ ⧸ (HT ⊔ Tor)) = Nat.card ((Fin r → ℤ) ⧸ Λ)
      rw [← hf_ker]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
    have hrel_tor : HT.relIndex (HT ⊔ Tor) = NumberField.Units.torsionOrder L := by
      let g : Tor →* ↥(HT ⊔ Tor) ⧸ HT.subgroupOf (HT ⊔ Tor) :=
        (QuotientGroup.mk' (HT.subgroupOf (HT ⊔ Tor))).comp (Subgroup.inclusion le_sup_right)
      have hg_surj : Function.Surjective g := by
        intro q
        induction q using QuotientGroup.induction_on with
        | H z =>
          obtain ⟨v, hv, t, ht, hvt⟩ := Subgroup.mem_sup.1 z.2
          refine ⟨⟨t, ht⟩, ?_⟩
          change QuotientGroup.mk (s := HT.subgroupOf (HT ⊔ Tor)) ⟨t, Subgroup.mem_sup_right ht⟩ =
            QuotientGroup.mk z
          rw [QuotientGroup.eq]
          change t⁻¹ * z.1 ∈ HT
          have h1 : t⁻¹ * z.1 = v := by rw [← hvt, mul_comm v t, inv_mul_cancel_left]
          rw [h1]; exact hv
      have hg_ker : g.ker = ⊥ := by
        rw [eq_bot_iff]
        rintro ⟨t, ht⟩ hker
        rw [MonoidHom.mem_ker] at hker
        have htH : t ∈ HT :=
          (QuotientGroup.eq_one_iff (N := HT.subgroupOf (HT ⊔ Tor))
            ⟨t, Subgroup.mem_sup_right ht⟩).1 hker
        have hmem : t ∈ HT ⊓ Tor := ⟨htH, ht⟩
        rw [hHT_disj, Subgroup.mem_bot] at hmem
        exact Subtype.ext hmem
      change Nat.card (↥(HT ⊔ Tor) ⧸ HT.subgroupOf (HT ⊔ Tor)) = Nat.card Tor
      exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective g hg_surj).toEquiv |>.symm.trans
        (Nat.card_congr (QuotientGroup.quotientBot.toEquiv.symm.trans
          (QuotientGroup.quotientMulEquivOfEq hg_ker.symm).toEquiv).symm))
    have hmul := Subgroup.relIndex_mul_index (le_sup_left : HT ≤ HT ⊔ Tor)
    rw [hrel_tor, hsup_idx] at hmul
    exact hmul
  have hΛ_ne : Λ.index ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hΛ_idx; exact hHT_idx_pos.ne' hΛ_idx.symm
  -- Additive isomorphism `eT : Additive (raySUnits L ∅ T) ≃+ Λ`.
  let toHT : raySUnits L ∅ T →* (𝓞 L)ˣ :=
    (unitsEquivRaySUnitsEmpty L).symm.toMonoidHom.comp (Subgroup.inclusion hle_empty)
  have htoHT_mem (x : raySUnits L ∅ T) : toHT x ∈ HT := by
    change (unitsEquivRaySUnitsEmpty L ((unitsEquivRaySUnitsEmpty L).symm ⟨x.1, hle_empty x.2⟩)).1 ∈
      raySUnits L ∅ T
    rw [MulEquiv.apply_symm_apply]
    exact x.2
  let eT_hom : Additive (raySUnits L ∅ T) →+ Λ :=
    (expL.comp toHT.toAdditive).codRestrict Λ fun x ↦ ⟨Additive.ofMul (toHT x.toMul), htoHT_mem x.toMul, rfl⟩
  have heT_bij : Function.Bijective eT_hom := by
    constructor
    · intro x₁ x₂ h
      have hsub : expL (Additive.ofMul (toHT (x₁.toMul * x₂.toMul⁻¹))) = 0 := by
        have h1 : expL (Additive.ofMul (toHT x₁.toMul)) = expL (Additive.ofMul (toHT x₂.toMul)) :=
          congrArg Subtype.val h
        rw [map_mul, map_inv, ofMul_mul, ofMul_inv, map_add, map_neg, h1, add_neg_cancel]
      have htor_mem : toHT (x₁.toMul * x₂.toMul⁻¹) ∈ NumberField.Units.torsion L := by
        have hm : Additive.ofMul (toHT (x₁.toMul * x₂.toMul⁻¹)) ∈ expL.ker := hsub
        rw [hexpL_ker] at hm
        exact hm
      have hker_mem : toHT (x₁.toMul * x₂.toMul⁻¹) ∈ HT ⊓ NumberField.Units.torsion L :=
        ⟨htoHT_mem _, htor_mem⟩
      rw [hHT_disj, Subgroup.mem_bot] at hker_mem
      have hmul1 : x₁.toMul * x₂.toMul⁻¹ = 1 := by
        have h1 : (unitsEquivRaySUnitsEmpty L).symm (Subgroup.inclusion hle_empty (x₁.toMul * x₂.toMul⁻¹)) =
            (unitsEquivRaySUnitsEmpty L).symm 1 := hker_mem.trans (map_one _).symm
        have h2 : Subgroup.inclusion hle_empty (x₁.toMul * x₂.toMul⁻¹) = 1 :=
          (unitsEquivRaySUnitsEmpty L).symm.injective h1
        exact Subtype.ext (congrArg (fun z : raySUnits L ∅ ∅ ↦ z.1) h2)
      exact Additive.toMul.injective (eq_of_mul_inv_eq_one hmul1)
    · rintro ⟨_, u, huT, rfl⟩
      let x : raySUnits L ∅ T := ⟨(unitsEquivRaySUnitsEmpty L u.toMul).1, huT⟩
      refine ⟨Additive.ofMul x, Subtype.ext ?_⟩
      change expL (Additive.ofMul ((unitsEquivRaySUnitsEmpty L).symm
        (unitsEquivRaySUnitsEmpty L u.toMul))) = expL u
      rw [MulEquiv.symm_apply_apply]
      rfl
  let eT : Additive (raySUnits L ∅ T) ≃ₗ[ℤ] Λ :=
    (AddEquiv.ofBijective eT_hom heT_bij).toIntLinearEquiv
  obtain ⟨bΛ, hbΛ_det⟩ := exists_basis_of_index_ne_zero Λ hΛ_ne
  refine ⟨⟨(bΛ.reindex η.symm).map eT.symm⟩, fun b₀ ↦ ?_⟩
  -- For ANY `ℤ`-basis `b₀` of `Additive (raySUnits L ∅ T)`, `eT ∘ b₀` is a `ℤ`-basis of `Λ`,
  -- whose coordinate matrix `A` in `Fin r → ℤ` has `|det A| = Λ.index`!
  let A : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun k j ↦ (eT (b₀ (η.symm j))).1 k
  have hA_det : (A.det.natAbs : ℕ) = Λ.index := by
    let bStd : Module.Basis (Fin r) ℤ (⊤ : AddSubgroup (Fin r → ℤ)).toIntSubmodule :=
      (Pi.basisFun ℤ (Fin r)).map (LinearEquiv.ofTop (⊤ : Submodule ℤ (Fin r → ℤ)) rfl).symm
    have hrel := AddSubgroup.relIndex_eq_natAbs_det Λ ⊤ (le_top : Λ ≤ ⊤) ((b₀.map eT).reindex η) bStd
    rw [AddSubgroup.relIndex_top_right] at hrel
    rw [hrel]
    congr 1; congr 1
    ext k j
    rw [Basis.toMatrix_apply]
    change (eT (b₀ (η.symm j))).1 k = ((Pi.basisFun ℤ (Fin r)).map
      (LinearEquiv.ofTop (⊤ : Submodule ℤ (Fin r → ℤ)) rfl).symm).repr
        ⟨(((b₀.map eT).reindex η) j).1, trivial⟩ k
    rw [Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm, Pi.basisFun_repr]
    simp [Basis.reindex_apply, Basis.map_apply]
  -- Express `placeLog L (inr i) (b₀ j)` as `(F_minor * A_real) i j`!
  let F_minor : Matrix {w : NumberField.InfinitePlace L // w ≠ w₀}
      {w : NumberField.InfinitePlace L // w ≠ w₀} ℝ :=
    Matrix.of fun i k ↦
      (i.1.mult : ℝ) * Real.log (i.1 ((NumberField.Units.fundSystem L (η k) : 𝓞 L) : L))
  let A_re : Matrix {w : NumberField.InfinitePlace L // w ≠ w₀}
      {w : NumberField.InfinitePlace L // w ≠ w₀} ℝ :=
    Matrix.of fun k j ↦ (A (η k) (η j) : ℝ)
  have hmat_eq : (Matrix.of fun (i j : {w : NumberField.InfinitePlace L // w ≠ w₀}) ↦
      placeLog L (S := ∅) (Sum.inr i.1) (b₀ j).toMul.1) = F_minor * A_re := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, F_minor, A_re, A]
    let u : (𝓞 L)ˣ := toHT (b₀ j).toMul
    have hu_val : ((u : 𝓞 L) : L) = ((b₀ j).toMul.1 : L) := by
      have h1 : (unitsEquivRaySUnitsEmpty L u).1 = (b₀ j).toMul.1 := by
        dsimp only [u, toHT]
        rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
        rfl
      exact congrArg Units.val h1
    have hrep_u := h_repL u
    have hc_eq (k : {w : NumberField.InfinitePlace L // w ≠ w₀}) :
        (eT (b₀ (η.symm (η j)))).1 (η k) = cL u (η k) := by
      simp only [Equiv.symm_apply_apply]
      rfl
    have hi_val : i.1 ((b₀ j).toMul.1 : L) =
        ∏ k : Fin r, (i.1 ((NumberField.Units.fundSystem L k : 𝓞 L) : L)) ^ (cL u k) := by
      rw [← hu_val]
      have hcoe : ((u : 𝓞 L) : L) =
          (((tL u : (𝓞 L)ˣ) : 𝓞 L) : L) *
            ∏ k : Fin r, ((NumberField.Units.fundSystem L k : 𝓞 L) : L) ^ (cL u k) := by
        let coeL : (𝓞 L)ˣ →* Lˣ := Units.map (algebraMap (𝓞 L) L).toMonoidHom
        have h1 := congrArg (fun z : (𝓞 L)ˣ ↦ (Units.coeHom L) (coeL z)) hrep_u
        rw [map_mul, map_mul, map_prod, map_prod] at h1
        simpa [coeL, map_zpow, Units.val_zpow_eq_zpow_val] using h1
      rw [hcoe, map_mul, map_prod]
      have ht1 : i.1 (((tL u : (𝓞 L)ˣ) : 𝓞 L) : L) = 1 :=
        (NumberField.Units.mem_torsion L).1 (tL u).2 i.1
      rw [ht1, one_mul]
      exact Finset.prod_congr rfl fun k _ ↦ map_zpow₀ i.1 _ _
    have hpos_f (k : Fin r) : 0 < i.1 ((NumberField.Units.fundSystem L k : 𝓞 L) : L) :=
      lt_of_le_of_ne (AbsoluteValue.nonneg _ _) (Ne.symm (mt (map_eq_zero i.1).1
        (NumberField.RingOfIntegers.coe_ne_zero_iff.2 (Units.ne_zero _))))
    have hlog : Real.log (i.1 ((b₀ j).toMul.1 : L)) =
        ∑ k : Fin r, (cL u k : ℝ) * Real.log (i.1 ((NumberField.Units.fundSystem L k : 𝓞 L) : L)) := by
      rw [hi_val, Real.log_prod fun k _ ↦ (zpow_pos (hpos_f k) _).ne']
      exact Finset.sum_congr rfl fun k _ ↦ Real.log_zpow _ _
    change (i.1.mult : ℝ) * Real.log (i.1 ((b₀ j).toMul.1 : L)) = _
    rw [hlog, Finset.mul_sum]
    rw [← Equiv.sum_comp η]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hc_eq k]
    ring
  have hdet_A_re : |A_re.det| = (Λ.index : ℝ) := by
    have h1 : A_re = Matrix.reindex η.symm η.symm (A.map (algebraMap ℤ ℝ)) := by
      ext k j; simp [A_re]
    rw [h1, Matrix.det_reindex_self]
    change |((algebraMap ℤ ℝ).mapMatrix A).det| = (Λ.index : ℝ)
    rw [← RingHom.map_det (algebraMap ℤ ℝ) A, eq_intCast, ← Int.cast_abs, ← Int.natCast_natAbs,
      Int.cast_natCast, hA_det]
  rw [hmat_eq, Matrix.det_mul, abs_mul, abs_det_fundSystem_minor_eq_regulator L w₀ η, hdet_A_re]
  have htor_ne : (NumberField.Units.torsionOrder L : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (NumberField.Units.torsionOrder_ne_zero L)
  have hidx_real : (NumberField.Units.torsionOrder L : ℝ) * (Λ.index : ℝ) =
      ((raySUnits L ∅ T).relIndex (raySUnits L ∅ ∅) : ℝ) := by
    rw [← hHT_idx]; exact_mod_cast hΛ_idx
  rw [mul_comm, ← hidx_real]
  field_simp [htor_ne]

/-- **Dirichlet `(S, T)`-unit basis, nonvanishing `logMinor`, and exact `(S, T)`-regulator formula
(for EVERY number field `L` and disjoint finite `S, T` with torsion-free `raySUnits L S T`):**
1. `Additive (raySUnits L S T)` admits a `ℤ`-basis indexed by `{i : S ⊕ InfinitePlace L // i ≠ inr w₀}`;
2. for EVERY such `ℤ`-basis `b`, `logMinor L Subtype.val (fun j ↦ (b j).toMul.1) ≠ 0`, and
   `Nat.card (IdeleRayClassGroup L S T) * |logMinor L Subtype.val (fun j ↦ (b j).toMul.1)| =`
   `  (classNumber L * regulator L / torsionOrder L) * (∏ w ∈ T, (w.q - 1)) * (∏ w ∈ S, log w.q)`. -/
theorem exists_basis_raySUnits_and_card_mul_logMinor {S T : Set (New.FinPlace L)}
    [Fintype S] (hT : T.Finite) (hST : Disjoint S T)
    (htf : ∀ ζ : Lˣ, IsOfFinOrder ζ → ζ ∈ raySUnits L S T → ζ = 1)
    (w₀ : NumberField.InfinitePlace L) :
    Nonempty (Module.Basis {i : S ⊕ NumberField.InfinitePlace L // i ≠ Sum.inr w₀} ℤ
      (Additive (raySUnits L S T))) ∧
    ∀ b : Module.Basis {i : S ⊕ NumberField.InfinitePlace L // i ≠ Sum.inr w₀} ℤ
        (Additive (raySUnits L S T)),
      logMinor L Subtype.val (fun j ↦ (b j).toMul.1) ≠ 0 ∧
      (Nat.card (New.IdeleRayClassGroup L S T) : ℝ) * |logMinor L Subtype.val (fun j ↦ (b j).toMul.1)| =
        ((NumberField.classNumber L : ℝ) * NumberField.Units.regulator L /
          (NumberField.Units.torsionOrder L : ℝ)) *
          (∏ w ∈ hT.toFinset, ((w.q : ℝ) - 1)) *
          (∏ w : S, Real.log (w.1.q : ℝ)) := by
  have hS : S.Finite := Set.toFinite S
  have hle_ST : raySUnits L ∅ T ≤ raySUnits L S T :=
    fun x hx ↦ ⟨hx.1, fun w hw ↦ hx.2 w fun hwT ↦ hw (Or.inr (by simpa using hwT))⟩
  have htf0 : ∀ ζ : Lˣ, IsOfFinOrder ζ → ζ ∈ raySUnits L ∅ T → ζ = 1 :=
    fun ζ hfin hmem ↦ htf ζ hfin (hle_ST hmem)
  obtain ⟨⟨b₀⟩, hb₀_det⟩ := exists_basis_raySUnits_empty_and_det L hT htf0 w₀
  obtain ⟨hcard_S, hord_idx_ne⟩ := card_ideleRayClassGroup_mul_ordS_index L hS hT hST
  obtain ⟨bS, hbS_det⟩ := exists_basis_of_index_ne_zero (ordSHom L T hS).range hord_idx_ne
  -- Lift each `bS w ∈ (ordSHom L T hS).range` to an element `uS w : Additive (raySUnits L S T)`.
  choose uS huS using fun w : hS.toFinset ↦ (bS w).2
  -- Equivalence `{i : S ⊕ InfinitePlace L // i ≠ inr w₀} ≃ hS.toFinset ⊕ {w : InfinitePlace L // w ≠ w₀}`.
  let eIdx : hS.toFinset ⊕ {w : NumberField.InfinitePlace L // w ≠ w₀} ≃
      {i : S ⊕ NumberField.InfinitePlace L // i ≠ Sum.inr w₀} :=
    { toFun := Sum.elim
        (fun w ↦ ⟨Sum.inl ⟨w.1, (Set.Finite.mem_toFinset _).1 w.2⟩, by simp⟩)
        (fun w ↦ ⟨Sum.inr w.1, by simp [w.2]⟩)
      invFun := fun i ↦ match i with
        | ⟨Sum.inl w, _⟩ => Sum.inl ⟨w.1, (Set.Finite.mem_toFinset _).2 w.2⟩
        | ⟨Sum.inr w, hw⟩ => Sum.inr ⟨w, fun h ↦ hw (congrArg Sum.inr h)⟩
      left_inv := fun o ↦ by cases o with | inl w => rfl | inr w => rfl
      right_inv := fun i ↦ by rcases i with ⟨w | w, hw⟩ <;> rfl }
  -- Inclusion `inc : Additive (raySUnits L ∅ T) →ₗ[ℤ] Additive (raySUnits L S T)`.
  let inc : Additive (raySUnits L ∅ T) →ₗ[ℤ] Additive (raySUnits L S T) :=
    (Subgroup.inclusion hle_ST).toAdditive.toIntLinearMap
  have hinc_inj : Function.Injective inc := fun x y h ↦
    Additive.toMul.injective (Subtype.ext (congrArg (fun z : Additive (raySUnits L S T) ↦ z.toMul.1) h))
  have hinc_range : LinearMap.range inc = (ordSHom L T hS).toIntLinearMap.ker := by
    ext x
    change x ∈ inc.range ↔ x ∈ (ordSHom L T hS).ker
    rw [ker_ordSHom L hS]
    constructor
    · rintro ⟨y, rfl⟩; exact y.toMul.2
    · intro hx; exact ⟨Additive.ofMul ⟨x.toMul.1, hx⟩, rfl⟩
  -- Build the splitting `ℤ`-basis `b_canon` on `hS.toFinset ⊕ {w // w ≠ w₀}`.
  let Φ : (hS.toFinset ⊕ {w : NumberField.InfinitePlace L // w ≠ w₀} → ℤ) →ₗ[ℤ]
      Additive (raySUnits L S T) :=
    Finsupp.linearCombination ℤ (Sum.elim uS (fun j ↦ inc (b₀ j))) ∘ₗ
      (Finsupp.linearEquivFunOnFinite ℤ ℤ _).symm.toLinearMap
  have hΦ_apply (f : hS.toFinset ⊕ {w : NumberField.InfinitePlace L // w ≠ w₀} → ℤ) :
      Φ f = (∑ w : hS.toFinset, f (Sum.inl w) • uS w) +
        inc (∑ j : {w : NumberField.InfinitePlace L // w ≠ w₀}, f (Sum.inr j) • b₀ j) := by
    simp only [Φ, LinearMap.comp_apply, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_fintype _ _ (fun i ↦ zero_smul ℤ (Sum.elim uS (fun j ↦ inc (b₀ j)) i)),
      Fintype.sum_sum_type, map_sum]
    simp only [Sum.elim_inl, Sum.elim_inr, map_zsmul]
    rfl
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · intro f₁ f₂ h
      have hsub : Φ (f₁ - f₂) = 0 := by rw [map_sub, h, sub_self]
      rw [hΦ_apply] at hsub
      have hord0 : ordSHom L T hS (∑ w : hS.toFinset, (f₁ - f₂) (Sum.inl w) • uS w) = 0 := by
        have h1 := congrArg (ordSHom L T hS) hsub
        rw [map_add, map_zero] at h1
        have hinc0 : ordSHom L T hS (inc (∑ j : {w : NumberField.InfinitePlace L // w ≠ w₀},
            (f₁ - f₂) (Sum.inr j) • b₀ j)) = 0 := by
          have hm : inc (∑ j : {w : NumberField.InfinitePlace L // w ≠ w₀},
              (f₁ - f₂) (Sum.inr j) • b₀ j) ∈ (ordSHom L T hS).toIntLinearMap.ker := by
            rw [← hinc_range]; exact ⟨_, rfl⟩
          exact hm
        rw [hinc0, add_zero] at h1
        exact h1
      have hlin_bS : ∑ w : hS.toFinset, (f₁ - f₂) (Sum.inl w) • bS w = 0 := by
        apply Subtype.ext
        rw [ZeroMemClass.coe_zero]
        change (AddSubgroup.subtype _) (∑ w : hS.toFinset, (f₁ - f₂) (Sum.inl w) • bS w) = 0
        rw [map_sum]
        have h1 : (∑ w : hS.toFinset, (AddSubgroup.subtype _) ((f₁ - f₂) (Sum.inl w) • bS w)) =
            ordSHom L T hS (∑ w : hS.toFinset, (f₁ - f₂) (Sum.inl w) • uS w) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [map_zsmul, map_zsmul, AddSubgroup.coe_subtype, huS w]
        exact h1.trans hord0
      have hf1 : ∀ w : hS.toFinset, (f₁ - f₂) (Sum.inl w) = 0 := by
        intro w
        have := congrArg (fun v ↦ bS.repr v w) hlin_bS
        simpa [map_sum, map_zsmul, Basis.repr_self, Finsupp.single_apply] using this
      have hinc_zero : inc (∑ j : {w : NumberField.InfinitePlace L // w ≠ w₀}, (f₁ - f₂) (Sum.inr j) • b₀ j) = 0 := by
        have hsum0 : (∑ w : hS.toFinset, (f₁ - f₂) (Sum.inl w) • uS w) = 0 :=
          Finset.sum_eq_zero fun w _ ↦ by rw [hf1 w, zero_zsmul]
        rw [hsum0, zero_add] at hsub
        exact hsub
      have hlin_b0 : (∑ j : {w : NumberField.InfinitePlace L // w ≠ w₀}, (f₁ - f₂) (Sum.inr j) • b₀ j) = 0 :=
        hinc_inj (hinc_zero.trans (map_zero inc).symm)
      have hf2 : ∀ j : {w : NumberField.InfinitePlace L // w ≠ w₀}, (f₁ - f₂) (Sum.inr j) = 0 := by
        intro j
        have := congrArg (fun v ↦ b₀.repr v j) hlin_b0
        simpa [map_sum, map_zsmul, Basis.repr_self, Finsupp.single_apply] using this
      funext o
      cases o with
      | inl w => exact sub_eq_zero.1 (hf1 w)
      | inr j => exact sub_eq_zero.1 (hf2 j)
    · intro x
      let cS := bS.repr ⟨ordSHom L T hS x, ⟨x, rfl⟩⟩
      let x₀ := x - ∑ w : hS.toFinset, cS w • uS w
      have hx₀_ker : x₀ ∈ (ordSHom L T hS).toIntLinearMap.ker := by
        change ordSHom L T hS x₀ = 0
        rw [map_sub, map_sum]
        have hsum : (∑ w : hS.toFinset, ordSHom L T hS (cS w • uS w)) = ordSHom L T hS x := by
          have hb := bS.sum_repr ⟨ordSHom L T hS x, ⟨x, rfl⟩⟩
          have hb' := congrArg Subtype.val hb
          simpa [cS, map_zsmul, huS] using hb'
        rw [hsum, sub_self]
      rw [← hinc_range] at hx₀_ker
      obtain ⟨y₀, hy₀⟩ := hx₀_ker
      let c₀ := b₀.repr y₀
      refine ⟨Sum.elim cS c₀, ?_⟩
      rw [hΦ_apply]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have hy_eq : ∑ j : {w : NumberField.InfinitePlace L // w ≠ w₀}, c₀ j • b₀ j = y₀ :=
        b₀.sum_repr y₀
      rw [hy_eq, hy₀]
      simp [x₀]
  let b_split : Module.Basis (hS.toFinset ⊕ {w : NumberField.InfinitePlace L // w ≠ w₀}) ℤ
      (Additive (raySUnits L S T)) :=
    (Pi.basisFun ℤ _).map (LinearEquiv.ofBijective Φ hΦ_bij)
  have hb_split_inl (w : hS.toFinset) : b_split (Sum.inl w) = uS w := by
    rw [Basis.map_apply, Pi.basisFun_apply]
    let f : hS.toFinset ⊕ {w : NumberField.InfinitePlace L // w ≠ w₀} → ℤ :=
      Pi.single (Sum.inl w) 1
    change Φ f = uS w
    rw [hΦ_apply]
    have h1 : (∑ v : hS.toFinset, f (Sum.inl v) • uS v) = uS w := by
      rw [Finset.sum_eq_single w]
      · simp [f]
      · intro v _ hne
        simp [f, Pi.single_eq_of_ne (show (Sum.inl v : hS.toFinset ⊕ {w : NumberField.InfinitePlace L // w ≠ w₀}) ≠ Sum.inl w by
          intro h; exact hne (Sum.inl.inj h))]
      · intro h; exact absurd (Finset.mem_univ w) h
    have h2 : (∑ j : {w : NumberField.InfinitePlace L // w ≠ w₀}, f (Sum.inr j) • b₀ j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [f]
    rw [h1, h2, map_zero, add_zero]
  have hb_split_inr (j : {w : NumberField.InfinitePlace L // w ≠ w₀}) :
      b_split (Sum.inr j) = inc (b₀ j) := by
    rw [Basis.map_apply, Pi.basisFun_apply]
    let f : hS.toFinset ⊕ {w : NumberField.InfinitePlace L // w ≠ w₀} → ℤ :=
      Pi.single (Sum.inr j) 1
    change Φ f = inc (b₀ j)
    rw [hΦ_apply]
    have h1 : (∑ v : hS.toFinset, f (Sum.inl v) • uS v) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by simp [f]
    have h2 : (∑ k : {w : NumberField.InfinitePlace L // w ≠ w₀}, f (Sum.inr k) • b₀ k) = b₀ j := by
      rw [Finset.sum_eq_single j]
      · simp [f]
      · intro k _ hne
        simp [f, Pi.single_eq_of_ne (show (Sum.inr k : hS.toFinset ⊕ {w : NumberField.InfinitePlace L // w ≠ w₀}) ≠ Sum.inr j by
          intro h; exact hne (Sum.inr.inj h))]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [h1, zero_add, h2]
  let b_canon : Module.Basis {i : S ⊕ NumberField.InfinitePlace L // i ≠ Sum.inr w₀} ℤ
      (Additive (raySUnits L S T)) :=
    b_split.reindex eIdx
  -- Compute `|logMinor L Subtype.val (fun j ↦ (b_canon j).toMul.1)|` by block triangularity!
  have hcanon_det : |logMinor L Subtype.val (fun j ↦ (b_canon j).toMul.1)| =
      ((ordSHom L T hS).range.index : ℝ) * (∏ w ∈ hS.toFinset, Real.log (w.q : ℝ)) *
        (((raySUnits L ∅ T).relIndex (raySUnits L ∅ ∅) : ℝ) /
          (NumberField.Units.torsionOrder L : ℝ) * NumberField.Units.regulator L) := by
    unfold logMinor
    rw [← Matrix.det_reindex_self eIdx.symm]
    let M₁₁ : Matrix hS.toFinset hS.toFinset ℝ :=
      Matrix.of fun w v ↦ -(bS v).1 w * Real.log (w.1.q : ℝ)
    let M₂₁ : Matrix {w : NumberField.InfinitePlace L // w ≠ w₀} hS.toFinset ℝ :=
      Matrix.of fun i v ↦ placeLog L (S := S) (Sum.inr i.1) (uS v).toMul.1
    let M₂₂ : Matrix {w : NumberField.InfinitePlace L // w ≠ w₀}
        {w : NumberField.InfinitePlace L // w ≠ w₀} ℝ :=
      Matrix.of fun i j ↦ placeLog L (S := ∅) (Sum.inr i.1) (b₀ j).toMul.1
    have hblocks : Matrix.reindex eIdx.symm eIdx.symm
        (Matrix.of fun i j ↦ placeLog L i.1 (b_canon j).toMul.1) =
        Matrix.fromBlocks M₁₁ 0 M₂₁ M₂₂ := by
      ext a b
      cases a with
      | inl w =>
        cases b with
        | inl v =>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
            Matrix.fromBlocks_apply₁₁, Equiv.symm_symm, b_canon, Basis.reindex_apply,
            Equiv.symm_apply_apply, hb_split_inl, M₁₁]
          dsimp only [eIdx, Equiv.coe_fn_mk, Sum.elim_inl]
          rw [placeLog_inl_eq_neg_ordAt_mul_log]
          have hord : New.ordAt L w.1 (Additive.ofMul (uS v).toMul.1) = (bS v).1 w :=
            congrFun (huS v) w
          rw [hord]
        | inr j =>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
            Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Equiv.symm_symm, b_canon,
            Basis.reindex_apply, Equiv.symm_apply_apply, hb_split_inr]
          dsimp only [eIdx, Equiv.coe_fn_mk, Sum.elim_inl]
          rw [placeLog_inl_eq_neg_ordAt_mul_log]
          have hord0 : New.ordAt L w.1 (Additive.ofMul (inc (b₀ j)).toMul.1) = 0 := by
            have hm : inc (b₀ j) ∈ (ordSHom L T hS).toIntLinearMap.ker := by
              rw [← hinc_range]; exact ⟨b₀ j, rfl⟩
            exact congrFun hm w
          rw [hord0, Int.cast_zero, neg_zero, zero_mul]
      | inr i =>
        cases b with
        | inl v =>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
            Matrix.fromBlocks_apply₂₁, Equiv.symm_symm, b_canon, Basis.reindex_apply,
            Equiv.symm_apply_apply, hb_split_inl, M₂₁]
          rfl
        | inr j =>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
            Matrix.fromBlocks_apply₂₂, Equiv.symm_symm, b_canon, Basis.reindex_apply,
            Equiv.symm_apply_apply, hb_split_inr, M₂₂]
          rfl
    rw [hblocks, Matrix.det_fromBlocks_zero₁₂, abs_mul, hb₀_det b₀]
    congr 1
    -- Compute `|M₁₁.det| = (ordSHom L T hS).range.index * ∏ w ∈ hS.toFinset, Real.log w.q`.
    let Dlog : Matrix hS.toFinset hS.toFinset ℝ :=
      Matrix.diagonal fun w : hS.toFinset ↦ -Real.log (w.1.q : ℝ)
    let M_S : Matrix hS.toFinset hS.toFinset ℤ := Matrix.of fun w v ↦ (bS v).1 w
    have hM₁₁_eq : M₁₁ = Dlog * M_S.map (algebraMap ℤ ℝ) := by
      ext w v
      simp only [M₁₁, Dlog, M_S, Matrix.diagonal_mul, Matrix.map_apply, Matrix.of_apply, eq_intCast]
      ring
    rw [hM₁₁_eq, Matrix.det_mul, abs_mul, Matrix.det_diagonal]
    have hdet_D : |∏ w : hS.toFinset, -Real.log (w.1.q : ℝ)| =
        ∏ w ∈ hS.toFinset, Real.log (w.q : ℝ) := by
      rw [Finset.abs_prod]
      calc ∏ w : hS.toFinset, |-Real.log (w.1.q : ℝ)|
          = ∏ w : hS.toFinset, Real.log (w.1.q : ℝ) := by
            refine Finset.prod_congr rfl fun w _ ↦ ?_
            rw [abs_neg, abs_of_pos (Real.log_pos (by exact_mod_cast w.1.one_lt_q))]
        _ = ∏ w ∈ hS.toFinset, Real.log (w.q : ℝ) :=
            Finset.prod_coe_sort hS.toFinset (fun w ↦ Real.log (w.q : ℝ))
    have hdet_MS : |(M_S.map (algebraMap ℤ ℝ)).det| = ((ordSHom L T hS).range.index : ℝ) := by
      change |((algebraMap ℤ ℝ).mapMatrix M_S).det| = _
      rw [← RingHom.map_det (algebraMap ℤ ℝ) M_S, eq_intCast, ← Int.cast_abs, ← Int.natCast_natAbs,
        Int.cast_natCast, hbS_det]
    rw [hdet_D, hdet_MS, mul_comm]
  refine ⟨⟨b_canon⟩, fun b ↦ ?_⟩
  -- For ANY `ℤ`-basis `b`, change of basis `P = b_canon.toMatrix b ∈ GL(ℤ)` has `|det P| = 1`!
  let P : Matrix {i : S ⊕ NumberField.InfinitePlace L // i ≠ Sum.inr w₀}
      {i : S ⊕ NumberField.InfinitePlace L // i ≠ Sum.inr w₀} ℤ := b_canon.toMatrix b
  have hP_unit : IsUnit P.det := by
    have hmul : P * (b.toMatrix b_canon) = 1 := b_canon.toMatrix_mul_toMatrix_flip b
    exact isUnit_iff_exists_inv.2 ⟨(b.toMatrix b_canon).det, by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩
  have hP_abs : |(P.map (algebraMap ℤ ℝ)).det| = 1 := by
    change |((algebraMap ℤ ℝ).mapMatrix P).det| = 1
    rw [← RingHom.map_det (algebraMap ℤ ℝ) P, eq_intCast, ← Int.cast_abs]
    rcases Int.isUnit_iff.1 hP_unit with h | h <;> simp [h]
  have hmat_b : (Matrix.of fun (i j : {i : S ⊕ NumberField.InfinitePlace L // i ≠ Sum.inr w₀}) ↦
        placeLog L i.1 (b j).toMul.1) =
      (Matrix.of fun (i j : {i : S ⊕ NumberField.InfinitePlace L // i ≠ Sum.inr w₀}) ↦
        placeLog L i.1 (b_canon j).toMul.1) * P.map (algebraMap ℤ ℝ) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, eq_intCast]
    have hrep := b_canon.sum_repr (b j)
    have hlog := congrArg (fun z : Additive (raySUnits L S T) ↦ placeLogAddHom L i.1 (Additive.ofMul z.toMul.1)) hrep
    have h1 : placeLogAddHom L i.1 (Additive.ofMul (∑ k, b_canon.repr (b j) k • b_canon k).toMul.1) =
        ∑ k, (b_canon.repr (b j) k : ℝ) * placeLog L i.1 (b_canon k).toMul.1 := by
      let f : Additive (raySUnits L S T) →+ ℝ :=
        (placeLogAddHom L i.1).comp (raySUnits L S T).subtype.toAdditive
      change f (∑ k, b_canon.repr (b j) k • b_canon k) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_zsmul, zsmul_eq_mul]
      rfl
    change placeLogAddHom L i.1 (Additive.ofMul (b j).toMul.1) = _
    rw [← hlog, h1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm]
    congr 1
  have habs_eq : |logMinor L Subtype.val (fun j ↦ (b j).toMul.1)| =
      |logMinor L Subtype.val (fun j ↦ (b_canon j).toMul.1)| := by
    unfold logMinor
    rw [hmat_b, Matrix.det_mul, abs_mul, hP_abs, mul_one]
  -- Combine `habs_eq`, `hcanon_det`, `hcard_S`, and `card_ideleRayClassGroup_empty_mul_relIndex`!
  have hformula :
      (Nat.card (New.IdeleRayClassGroup L S T) : ℝ) * |logMinor L Subtype.val (fun j ↦ (b j).toMul.1)| =
        ((NumberField.classNumber L : ℝ) * NumberField.Units.regulator L /
          (NumberField.Units.torsionOrder L : ℝ)) *
          (∏ w ∈ hT.toFinset, ((w.q : ℝ) - 1)) *
          (∏ w ∈ hS.toFinset, Real.log (w.q : ℝ)) := by
    rw [habs_eq, hcanon_det]
    have h1 : (Nat.card (New.IdeleRayClassGroup L S T) : ℝ) * ((ordSHom L T hS).range.index : ℝ) =
        (Nat.card (New.IdeleRayClassGroup L ∅ T) : ℝ) := by exact_mod_cast hcard_S
    have h2 : (Nat.card (New.IdeleRayClassGroup L ∅ T) : ℝ) *
        ((raySUnits L ∅ T).relIndex (raySUnits L ∅ ∅) : ℝ) =
        (NumberField.classNumber L : ℝ) * ∏ w ∈ hT.toFinset, ((w.q : ℝ) - 1) := by
      have hn := card_ideleRayClassGroup_empty_mul_relIndex L hT
      have hcast : ((Nat.card (New.IdeleRayClassGroup L ∅ T) *
            (raySUnits L ∅ T).relIndex (raySUnits L ∅ ∅) : ℕ) : ℝ) =
          ((NumberField.classNumber L * ∏ w ∈ hT.toFinset, (w.q - 1) : ℕ) : ℝ) := by
        exact_mod_cast hn
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_prod] at hcast
      rw [hcast]
      congr 1
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [Nat.cast_sub (le_of_lt w.one_lt_q), Nat.cast_one]
    calc (Nat.card (New.IdeleRayClassGroup L S T) : ℝ) *
            (((ordSHom L T hS).range.index : ℝ) * (∏ w ∈ hS.toFinset, Real.log (w.q : ℝ)) *
              (((raySUnits L ∅ T).relIndex (raySUnits L ∅ ∅) : ℝ) /
                (NumberField.Units.torsionOrder L : ℝ) * NumberField.Units.regulator L))
        = ((Nat.card (New.IdeleRayClassGroup L S T) : ℝ) * ((ordSHom L T hS).range.index : ℝ)) *
            ((raySUnits L ∅ T).relIndex (raySUnits L ∅ ∅) : ℝ) *
            (NumberField.Units.regulator L / (NumberField.Units.torsionOrder L : ℝ)) *
            (∏ w ∈ hS.toFinset, Real.log (w.q : ℝ)) := by ring
      _ = ((Nat.card (New.IdeleRayClassGroup L ∅ T) : ℝ) *
            ((raySUnits L ∅ T).relIndex (raySUnits L ∅ ∅) : ℝ)) *
            (NumberField.Units.regulator L / (NumberField.Units.torsionOrder L : ℝ)) *
            (∏ w ∈ hS.toFinset, Real.log (w.q : ℝ)) := by rw [h1]
      _ = ((NumberField.classNumber L : ℝ) * ∏ w ∈ hT.toFinset, ((w.q : ℝ) - 1)) *
            (NumberField.Units.regulator L / (NumberField.Units.torsionOrder L : ℝ)) *
            (∏ w ∈ hS.toFinset, Real.log (w.q : ℝ)) := by rw [h2]
      _ = _ := by ring
  have hS_prod_eq : (∏ w ∈ hS.toFinset, Real.log (w.q : ℝ)) = ∏ w : S, Real.log (w.1.q : ℝ) := by
    rw [← Finset.prod_coe_sort hS.toFinset (fun w ↦ Real.log (w.q : ℝ))]
    refine Finset.prod_bij (fun w _ ↦ (⟨w.1, (Set.Finite.mem_toFinset _).1 w.2⟩ : S))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : S ↦ z.1) h))
      (fun w _ ↦ ⟨⟨w.1, (Set.Finite.mem_toFinset _).2 w.2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  refine ⟨?_, by rw [← hS_prod_eq]; exact hformula⟩
  -- Deduce `logMinor ≠ 0` directly from positivity of the RHS of `hformula`!
  have hcl_pos : (0 : ℝ) < (NumberField.classNumber L : ℝ) :=
    Nat.cast_pos.2 (NumberField.classNumber_pos L)
  have hreg_pos : 0 < NumberField.Units.regulator L := NumberField.Units.regulator_pos L
  have htor_pos : (0 : ℝ) < (NumberField.Units.torsionOrder L : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (NumberField.Units.torsionOrder_ne_zero L))
  have hT_pos : 0 < ∏ w ∈ hT.toFinset, ((w.q : ℝ) - 1) :=
    Finset.prod_pos fun w _ ↦ sub_pos.2 (by exact_mod_cast w.one_lt_q)
  have hS_pos : 0 < ∏ w ∈ hS.toFinset, Real.log (w.q : ℝ) :=
    Finset.prod_pos fun w _ ↦ Real.log_pos (by exact_mod_cast w.one_lt_q)
  have hrhs_pos : 0 < ((NumberField.classNumber L : ℝ) * NumberField.Units.regulator L /
      (NumberField.Units.torsionOrder L : ℝ)) *
      (∏ w ∈ hT.toFinset, ((w.q : ℝ) - 1)) *
      (∏ w ∈ hS.toFinset, Real.log (w.q : ℝ)) := by positivity
  intro h0
  rw [h0, abs_zero, mul_zero] at hformula
  exact hrhs_pos.ne hformula

end SUnitRegulator

/-! ### 3. Complete DKSW Lemma 2.12–2.13 smoothed & ramified-or-inert `Σ_c`-depleted formula -/

section AbelianCMSmoothedRegulator

variable {F H : Type} [Field F] [New.EmbeddedNumberField F]
  [Field H] [New.EmbeddedNumberField H] [IsCMField H]
  [Algebra F H] [IsScalarTower F H New.Ω] [IsGalois F H]
  [Algebra F (maximalRealSubfield H)] [IsScalarTower F (maximalRealSubfield H) H]
  [IsScalarTower F (maximalRealSubfield H) New.Ω] [IsGalois F (maximalRealSubfield H)]

private lemma exists_finPlace_below {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (v : New.FinPlace K) :
    ∃ w : New.FinPlace L, w.below K = v := by
  obtain ⟨P, _, hP_prime, hP_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral v.asIdeal (⊥ : Ideal (𝓞 L))
      (by simp [Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))])
  have hP_ne : P ≠ ⊥ := by
    intro hbot
    have h0 : v.asIdeal = ⊥ := by
      rw [← hP_under, hbot]
      exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))
    exact v.ne_bot h0
  exact ⟨⟨P, hP_prime, hP_ne⟩, HeightOneSpectrum.ext hP_under⟩

private lemma finite_places_above_one {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (v : New.FinPlace K) :
    ({u : New.FinPlace L | u.below K = v} : Set (New.FinPlace L)).Finite := by
  obtain ⟨w₀, hw₀⟩ := exists_finPlace_below (L := L) v
  have hefg := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := K) (L := L) (w := w₀)
  rw [hw₀] at hefg
  refine Set.finite_of_ncard_ne_zero fun h0 ↦ ?_
  rw [h0, zero_mul] at hefg
  exact Module.finrank_pos.ne hefg

private lemma finite_places_above_finset {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (B : Finset (New.FinPlace K)) :
    ({u : New.FinPlace L | u.below K ∈ B} : Set (New.FinPlace L)).Finite := by
  have hEq : ({u : New.FinPlace L | u.below K ∈ B} : Set (New.FinPlace L)) =
      ⋃ v ∈ (B : Set (New.FinPlace K)), {u : New.FinPlace L | u.below K = v} := by
    ext u; simp
  rw [hEq]
  exact B.finite_toSet.biUnion fun v _ ↦ finite_places_above_one v

private lemma below_below_eq {K M L : Type} [Field K] [NumberField K]
    [Field M] [NumberField M] [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    (u : New.FinPlace L) : (u.below M).below K = u.below K := by
  apply HeightOneSpectrum.ext
  change Ideal.comap (algebraMap (𝓞 K) (𝓞 M)) (Ideal.comap (algebraMap (𝓞 M) (𝓞 L)) u.asIdeal) =
    Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) u.asIdeal
  rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]

private lemma card_quot_decomp_eq_above {K L : Type} [Field K] [New.EmbeddedNumberField K]
    [Field L] [New.EmbeddedNumberField L] [Algebra K L] [IsScalarTower K L New.Ω] [IsGalois K L]
    (U : OpenSubgroup Gal(New.Ω / K)) [U.toSubgroup.Normal] [New.IsProGalois U.toSubgroup L New.Ω]
    (v : New.FinPlace K) :
    Nat.card ((Gal(New.Ω / K) ⧸ U.toSubgroup) ⧸
        (New.decompGroup Gal(New.Ω / K) (New.placeOver v)).map (QuotientGroup.mk' U.toSubgroup)) =
      {u : New.FinPlace L | u.below K = v}.ncard := by
  let G := Gal(New.Ω / K) ⧸ U.toSubgroup
  let A := New.placeOver v
  let D_v : Subgroup G := (New.decompGroup Gal(New.Ω / K) A).map (QuotientGroup.mk' U.toSubgroup)
  obtain ⟨w₀, hw₀, hw₀_below⟩ := v.isPlaceOver_placeOver.exists_above (L := L)
  let : Fact U.toSubgroup.IsOpen := ⟨U.isOpen'⟩
  have h1 := v.isPlaceOver_placeOver.relIndex_decompGroup_eq U.toSubgroup hw₀
  have hcard_D : Nat.card D_v = w₀.asIdeal.ramificationIdx (𝓞 K) * w₀.asIdeal.inertiaDeg (𝓞 K) := by
    let resD : New.decompGroup Gal(New.Ω / K) A →* D_v :=
      ((QuotientGroup.mk' U.toSubgroup).comp (New.decompGroup Gal(New.Ω / K) A).subtype).codRestrict D_v
        fun g ↦ ⟨g.1, g.2, rfl⟩
    have hsurj : Function.Surjective resD := by rintro ⟨_, g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩
    have hker : resD.ker = U.toSubgroup.subgroupOf (New.decompGroup Gal(New.Ω / K) A) := by
      ext ⟨g, hg⟩
      simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
      exact ⟨fun h ↦ (QuotientGroup.eq_one_iff g).1 (congrArg Subtype.val h),
        fun h ↦ Subtype.ext ((QuotientGroup.eq_one_iff g).2 h)⟩
    have h2 : Nat.card D_v = U.toSubgroup.relIndex (New.decompGroup Gal(New.Ω / K) A) := by
      rw [Subgroup.relIndex, Subgroup.index_eq_card, ← hker]
      exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective resD hsurj).toEquiv).symm
    exact h2.trans h1
  have hcard_G : Nat.card G = Module.finrank K L := by
    rw [← Subgroup.index_eq_card]
    exact (New.eq_fixingSubgroup_of_isProGalois (K := K) (L := L) (V := U.toSubgroup)).2
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup D_v
  have hefg := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := K) (L := L) (w := w₀)
  rw [hw₀_below] at hefg
  have hef_pos : 0 < w₀.asIdeal.ramificationIdx (𝓞 K) * w₀.asIdeal.inertiaDeg (𝓞 K) :=
    mul_pos (w₀.asIdeal.ramificationIdx_pos (𝓞 K)) (w₀.asIdeal.inertiaDeg_pos (𝓞 K))
  rw [hcard_G, hcard_D] at hlag
  exact Nat.eq_of_mul_eq_mul_right hef_pos (hlag.symm.trans hefg.symm)

/-- When `c ∈ D_v`, the fibre of `H` over `v` bijects onto the fibre of `H⁺` over `v` via
`w ↦ w.below H⁺`, and every `w ∣ v` satisfies `e(w | H⁺) * f(w | H⁺) = 2` and `star w = w`. -/
private lemma fibre_bij_and_ef_two_of_conj_mem_decomp
    (U : OpenSubgroup Gal(New.Ω / F)) [U.toSubgroup.Normal] [New.IsProGalois U.toSubgroup H New.Ω]
    [IsMulCommutative (Gal(New.Ω / F) ⧸ U.toSubgroup)]
    {c : Gal(New.Ω / F) ⧸ U.toSubgroup}
    (U_plus : OpenSubgroup Gal(New.Ω / F)) [U_plus.toSubgroup.Normal]
    [New.IsProGalois U_plus.toSubgroup (maximalRealSubfield H) New.Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    {v : New.FinPlace F}
    (hcd : c ∈ (New.decompGroup Gal(New.Ω / F) (New.placeOver v)).map (QuotientGroup.mk' U.toSubgroup)) :
    let Hplus := maximalRealSubfield H
    (∀ w₁ w₂ : New.FinPlace H, w₁.below F = v → w₂.below F = v →
      w₁.below Hplus = w₂.below Hplus → w₁ = w₂) ∧
    (∀ w : New.FinPlace H, w.below F = v →
      w.asIdeal.ramificationIdx (𝓞 Hplus) * w.asIdeal.inertiaDeg (𝓞 Hplus) = 2) := by
  intro Hplus
  let G := Gal(New.Ω / F) ⧸ U.toSubgroup
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := IsMulCommutative.is_comm.comm }
  let A := New.placeOver v
  let D_v : Subgroup G := (New.decompGroup Gal(New.Ω / F) A).map (QuotientGroup.mk' U.toSubgroup)
  let C : Subgroup G := Subgroup.zpowers c
  have hU_le : U.toSubgroup ≤ U_plus.toSubgroup := by
    rw [hU_plus]
    intro g hg
    change QuotientGroup.mk g ∈ C
    rw [(QuotientGroup.eq_one_iff g).2 hg]
    exact C.one_mem
  have hC_le_D : C ≤ D_v := Subgroup.zpowers_le.2 hcd
  have hncard : {u : New.FinPlace H | u.below F = v}.ncard =
      {u : New.FinPlace Hplus | u.below F = v}.ncard := by
    rw [← card_quot_decomp_eq_above (L := H) U v,
      ← card_quot_decomp_eq_above (L := Hplus) U_plus v]
    let qMap : G →* Gal(New.Ω / F) ⧸ U_plus.toSubgroup :=
      QuotientGroup.map U.toSubgroup U_plus.toSubgroup (MonoidHom.id _) hU_le
    have hqMap_surj : Function.Surjective qMap := by
      intro y; induction y using QuotientGroup.induction_on with | H g => exact ⟨QuotientGroup.mk g, rfl⟩
    have hqMap_ker : qMap.ker = C := by
      ext x
      induction x using QuotientGroup.induction_on with
      | H g =>
        rw [MonoidHom.mem_ker]
        change QuotientGroup.mk (s := U_plus.toSubgroup) g = 1 ↔ _
        rw [QuotientGroup.eq_one_iff g, hU_plus]; rfl
    let Dp : Subgroup (Gal(New.Ω / F) ⧸ U_plus.toSubgroup) :=
      (New.decompGroup Gal(New.Ω / F) A).map (QuotientGroup.mk' U_plus.toSubgroup)
    have hDp_eq : Dp = D_v.map qMap := by
      change (New.decompGroup Gal(New.Ω / F) A).map (qMap.comp (QuotientGroup.mk' U.toSubgroup)) = _
      rw [← Subgroup.map_map]
    have : Dp.Normal := by
      constructor
      intro n hn g
      obtain ⟨x, rfl⟩ := hqMap_surj g
      obtain ⟨y, rfl⟩ := hqMap_surj n
      have hcomm : qMap x * qMap y * (qMap x)⁻¹ = qMap y := by
        rw [← map_mul, ← map_inv, ← map_mul, mul_comm x y, mul_assoc, mul_inv_cancel, mul_one]
      rwa [hcomm]
    let f : G →* (Gal(New.Ω / F) ⧸ U_plus.toSubgroup) ⧸ Dp := (QuotientGroup.mk' Dp).comp qMap
    have hf_surj : Function.Surjective f := (QuotientGroup.mk'_surjective Dp).comp hqMap_surj
    have hf_ker : f.ker = D_v := by
      ext x
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, hDp_eq]
      constructor
      · rintro ⟨d, hd, hdx⟩
        have hx : x * d⁻¹ ∈ qMap.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hdx, mul_inv_cancel]
        rw [hqMap_ker] at hx
        have h1 : x = (x * d⁻¹) * d := by group
        rw [h1]
        exact D_v.mul_mem (hC_le_D hx) hd
      · intro hx; exact ⟨x, hx, rfl⟩
    change Nat.card (G ⧸ D_v) = Nat.card ((Gal(New.Ω / F) ⧸ U_plus.toSubgroup) ⧸ Dp)
    rw [← hf_ker]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
  have hfinH := finite_places_above_one (K := F) (L := H) v
  have hfinHp := finite_places_above_one (K := F) (L := Hplus) v
  let belowFun : hfinH.toFinset → hfinHp.toFinset := fun u ↦
    ⟨u.1.below Hplus, (Set.Finite.mem_toFinset _).2 (by
      change (u.1.below Hplus).below F = v
      rw [below_below_eq]; exact (Set.Finite.mem_toFinset _).1 u.2)⟩
  have hsurj : Function.Surjective belowFun := by
    rintro ⟨up, hup⟩
    obtain ⟨P, _, hP_prime, hP_under⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral up.asIdeal (⊥ : Ideal (𝓞 H))
        (by simp [Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 Hplus) (𝓞 H))])
    have hP_ne : P ≠ ⊥ := by
      intro hbot
      have h0 : up.asIdeal = ⊥ := by
        rw [← hP_under, hbot]
        exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 Hplus) (𝓞 H))
      exact up.ne_bot h0
    let u : New.FinPlace H := ⟨P, hP_prime, hP_ne⟩
    have hu_Hp : u.below Hplus = up := HeightOneSpectrum.ext hP_under
    have hu_F : u.below F = v := by
      rw [← below_below_eq (M := Hplus), hu_Hp]
      exact (Set.Finite.mem_toFinset _).1 hup
    exact ⟨⟨u, (Set.Finite.mem_toFinset _).2 hu_F⟩, Subtype.ext hu_Hp⟩
  have hcard_eq : Fintype.card hfinH.toFinset = Fintype.card hfinHp.toFinset := by
    simp only [Fintype.card_coe]
    rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset]
    simpa using hncard
  have hbij : Function.Bijective belowFun :=
    (Fintype.bijective_iff_surjective_and_card belowFun).2 ⟨hsurj, hcard_eq⟩
  have hinj : ∀ w₁ w₂ : New.FinPlace H, w₁.below F = v → w₂.below F = v →
      w₁.below Hplus = w₂.below Hplus → w₁ = w₂ := fun w₁ w₂ h1 h2 heq ↦
    congrArg Subtype.val (hbij.1 (a₁ := ⟨w₁, (Set.Finite.mem_toFinset _).2 h1⟩)
      (a₂ := ⟨w₂, (Set.Finite.mem_toFinset _).2 h2⟩) (Subtype.ext heq))
  refine ⟨hinj, fun w hw ↦ ?_⟩
  have hfib : {u : New.FinPlace H | u.below Hplus = w.below Hplus} = {w} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hu
      have hu_F : u.below F = v := by rw [← below_below_eq (M := Hplus), hu, below_below_eq, hw]
      exact hinj u w hu_F hw hu
    · rintro rfl; rfl
  have hefg := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := Hplus) (L := H) (w := w)
  rw [hfib, Set.ncard_singleton, one_mul, Algebra.IsQuadraticExtension.finrank_eq_two Hplus H] at hefg
  exact hefg

/-- Helper: product of `(u.q - 1)` over all primes of `L` above `B : Finset (FinPlace K)` equals
`∏ v ∈ B, ((v.q : ℝ) ^ f(w₀ v) - 1) ^ #{u ∣ v}` when `L / K` is Galois. -/
private lemma prod_q_sub_one_above {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (B : Finset (New.FinPlace K)) (w₀ : New.FinPlace K → New.FinPlace L)
    (hw₀ : ∀ v ∈ B, (w₀ v).below K = v) :
    (∏ u ∈ (finite_places_above_finset (K := K) (L := L) B).toFinset, ((u.q : ℝ) - 1)) =
      ∏ v ∈ B, ((v.q : ℝ) ^ (w₀ v).asIdeal.inertiaDeg (𝓞 K) - 1) ^
        {u : New.FinPlace L | u.below K = v}.ncard := by
  let S := (finite_places_above_finset (K := K) (L := L) B).toFinset
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun u : New.FinPlace L ↦ u.below K) (t := B)
    (fun u hu ↦ (Set.Finite.mem_toFinset (finite_places_above_finset (K := K) (L := L) B)).1 hu)]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hfib_eq : S.filter (fun u ↦ u.below K = v) = (finite_places_above_one (K := K) (L := L) v).toFinset := by
    ext u
    simp only [S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hv, h⟩⟩
  rw [hfib_eq]
  have hconst : ∀ u ∈ (finite_places_above_one (K := K) (L := L) v).toFinset,
      ((u.q : ℝ) - 1) = (v.q : ℝ) ^ (w₀ v).asIdeal.inertiaDeg (𝓞 K) - 1 := by
    intro u hu
    have hu_below : u.below K = v := (Set.Finite.mem_toFinset _).1 hu
    have hu_lies : u.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hu_below.symm⟩
    have hw₀_lies : (w₀ v).asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal (hw₀ v hv).symm⟩
    have hf : u.asIdeal.inertiaDeg (𝓞 K) = (w₀ v).asIdeal.inertiaDeg (𝓞 K) := by
      rw [← Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal u.asIdeal Gal(L/K),
        ← Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal (w₀ v).asIdeal Gal(L/K)]
    have hq : u.q = v.q ^ (w₀ v).asIdeal.inertiaDeg (𝓞 K) := by
      change u.asIdeal.absNorm = v.asIdeal.absNorm ^ (w₀ v).asIdeal.inertiaDeg (𝓞 K)
      rw [← hf]
      exact (Ideal.absNorm_pow_inertiaDeg v.asIdeal u.asIdeal).symm
    rw [hq, Nat.cast_pow]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  congr 1
  rw [← Set.ncard_coe_finset]
  simp

/-- Helper: inclusion `H⁺ˣ →* Hˣ` maps `raySUnits H⁺ S_Hp T_Hp` into `raySUnits H S_H T_H`, and
is an isomorphism whenever `S_H` consists of `star`-fixed primes and `raySUnits H S_H T_H` is
torsion-free. -/
private def cmRaySUnitsEquiv
    {S_H T_H : Set (New.FinPlace H)}
    (hS_fix : ∀ w ∈ S_H, ∀ w' : New.FinPlace H, w'.below (maximalRealSubfield H) =
      w.below (maximalRealSubfield H) → w' = w)
    (hS_sat : ∀ w : New.FinPlace H, w ∈ S_H ↔ w.below (maximalRealSubfield H) ∈
      (FinPlace.below (maximalRealSubfield H)) '' S_H)
    (hT_sat : ∀ w : New.FinPlace H, w ∈ T_H ↔ w.below (maximalRealSubfield H) ∈
      (FinPlace.below (maximalRealSubfield H)) '' T_H)
    (htf : ∀ ζ : Hˣ, IsOfFinOrder ζ → ζ ∈ raySUnits H S_H T_H → ζ = 1) :
    raySUnits (maximalRealSubfield H)
        ((FinPlace.below (maximalRealSubfield H)) '' S_H)
        ((FinPlace.below (maximalRealSubfield H)) '' T_H) ≃*
      raySUnits H S_H T_H := by
  let Hplus := maximalRealSubfield H
  let belowHp := FinPlace.below Hplus (L := H)
  have hval_lt (w : New.FinPlace H) (y : Hplus) :
      w.valuation H (algebraMap Hplus H y) < 1 ↔ (belowHp w).valuation Hplus y < 1 := by
    have hpow := NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap (belowHp w) w y
    have hne : ∀ z : H, w.valuation H z < 1 ↔
        NumberField.FinitePlace.equivHeightOneSpectrum.symm w z < 1 := by
      intro z
      rw [NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply,
        NumberField.FinitePlace.norm_embedding', ← NNReal.coe_one, NNReal.coe_lt_coe,
        WithZeroMulInt.toNNReal_lt_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal w)]
    have hne' : ∀ z : Hplus, (belowHp w).valuation Hplus z < 1 ↔
        NumberField.FinitePlace.equivHeightOneSpectrum.symm (belowHp w) z < 1 := by
      intro z
      rw [NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply,
        NumberField.FinitePlace.norm_embedding', ← NNReal.coe_one, NNReal.coe_lt_coe,
        WithZeroMulInt.toNNReal_lt_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal (belowHp w))]
    rw [hne, hne', hpow]
    have hef_pos : 0 < w.asIdeal.ramificationIdx (𝓞 Hplus) * w.asIdeal.inertiaDeg (𝓞 Hplus) :=
      mul_pos (w.asIdeal.ramificationIdx_pos (𝓞 Hplus)) (w.asIdeal.inertiaDeg_pos (𝓞 Hplus))
    exact pow_lt_one_iff_of_nonneg (AbsoluteValue.nonneg _ _) hef_pos.ne'
  have hval_eq (w : New.FinPlace H) (y : Hplus) :
      w.valuation H (algebraMap Hplus H y) = 1 ↔ (belowHp w).valuation Hplus y = 1 := by
    have hpow := NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap (belowHp w) w y
    have hne : ∀ z : H, w.valuation H z = 1 ↔
        NumberField.FinitePlace.equivHeightOneSpectrum.symm w z = 1 := by
      intro z
      rw [NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply,
        NumberField.FinitePlace.norm_embedding', ← NNReal.coe_one, NNReal.coe_inj,
        ← map_one (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w))]
      exact ((WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal w)).injective.eq_iff).symm
    have hne' : ∀ z : Hplus, (belowHp w).valuation Hplus z = 1 ↔
        NumberField.FinitePlace.equivHeightOneSpectrum.symm (belowHp w) z = 1 := by
      intro z
      rw [NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply,
        NumberField.FinitePlace.norm_embedding', ← NNReal.coe_one, NNReal.coe_inj,
        ← map_one (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero (belowHp w)))]
      exact ((WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal (belowHp w))).injective.eq_iff).symm
    rw [hne, hne', hpow]
    have hef_pos : 0 < w.asIdeal.ramificationIdx (𝓞 Hplus) * w.asIdeal.inertiaDeg (𝓞 Hplus) :=
      mul_pos (w.asIdeal.ramificationIdx_pos (𝓞 Hplus)) (w.asIdeal.inertiaDeg_pos (𝓞 Hplus))
    exact pow_eq_one_iff_of_nonneg (AbsoluteValue.nonneg _ _) hef_pos.ne'
  have hmem_iff (t : Hplusˣ) :
      t.map Hplus.subtype ∈ raySUnits H S_H T_H ↔ t ∈ raySUnits Hplus (belowHp '' S_H) (belowHp '' T_H) := by
    constructor
    · intro ht
      refine ⟨fun wp hwp ↦ ?_, fun wp hwp ↦ ?_⟩
      · obtain ⟨w, hwT, rfl⟩ := hwp
        have h1 := ht.1 w hwT
        have h2 : Valued.v (((New.principalIdele (t.map Hplus.subtype)).val w : New.LocField w) - 1) =
            w.valuation H (algebraMap Hplus H ((t : Hplus) - 1)) := by
          have ha : ((New.principalIdele (t.map Hplus.subtype)).val w : New.LocField w) - 1 =
              algebraMap H (New.LocField w) (algebraMap Hplus H ((t : Hplus) - 1)) := by
            rw [map_sub, map_one, map_sub, map_one]; rfl
          rw [ha]
          exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _
        have h3 : Valued.v (((New.principalIdele t).val (belowHp w) : New.LocField (belowHp w)) - 1) =
            (belowHp w).valuation Hplus ((t : Hplus) - 1) := by
          have ha : ((New.principalIdele t).val (belowHp w) : New.LocField (belowHp w)) - 1 =
              algebraMap Hplus (New.LocField (belowHp w)) ((t : Hplus) - 1) := by
            rw [map_sub, map_one]; rfl
          rw [ha]
          exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (belowHp w) _
        rw [h2] at h1
        rw [h3]
        exact (hval_lt w _).1 h1
      · obtain ⟨w, hw⟩ := exists_finPlace_below (L := H) wp
        have hw' : belowHp w = wp := hw
        subst hw'
        have hw_not : w ∉ S_H ∪ T_H := by
          rintro (hwS | hwT)
          · exact hwp (Or.inl ⟨w, hwS, rfl⟩)
          · exact hwp (Or.inr ⟨w, hwT, rfl⟩)
        have h1 : w.valuation H (algebraMap Hplus H (t : Hplus)) = 1 :=
          (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (algebraMap Hplus H (t : Hplus))).symm.trans
            (ht.2 w hw_not)
        exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (belowHp w) (t : Hplus)).trans
          ((hval_eq w (t : Hplus)).1 h1)
    · intro ht
      refine ⟨fun w hwT ↦ ?_, fun w hwST ↦ ?_⟩
      · have h1 := ht.1 (belowHp w) ⟨w, hwT, rfl⟩
        have h2 : Valued.v (((New.principalIdele (t.map Hplus.subtype)).val w : New.LocField w) - 1) =
            w.valuation H (algebraMap Hplus H ((t : Hplus) - 1)) := by
          have ha : ((New.principalIdele (t.map Hplus.subtype)).val w : New.LocField w) - 1 =
              algebraMap H (New.LocField w) (algebraMap Hplus H ((t : Hplus) - 1)) := by
            rw [map_sub, map_one, map_sub, map_one]; rfl
          rw [ha]
          exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _
        have h3 : Valued.v (((New.principalIdele t).val (belowHp w) : New.LocField (belowHp w)) - 1) =
            (belowHp w).valuation Hplus ((t : Hplus) - 1) := by
          have ha : ((New.principalIdele t).val (belowHp w) : New.LocField (belowHp w)) - 1 =
              algebraMap Hplus (New.LocField (belowHp w)) ((t : Hplus) - 1) := by
            rw [map_sub, map_one]; rfl
          rw [ha]
          exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (belowHp w) _
        rw [h3] at h1
        rw [h2]
        exact (hval_lt w _).2 h1
      · have hwp : belowHp w ∉ belowHp '' S_H ∪ belowHp '' T_H := by
          rintro (hS' | hT')
          · exact hwST (Or.inl ((hS_sat w).2 hS'))
          · exact hwST (Or.inr ((hT_sat w).2 hT'))
        have h1 : (belowHp w).valuation Hplus (t : Hplus) = 1 :=
          (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (belowHp w) (t : Hplus)).symm.trans
            (ht.2 (belowHp w) hwp)
        exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (algebraMap Hplus H (t : Hplus))).trans
          ((hval_eq w (t : Hplus)).2 h1)
  let extHom : raySUnits Hplus (belowHp '' S_H) (belowHp '' T_H) →* raySUnits H S_H T_H :=
    ((Units.map Hplus.subtype.toMonoidHom).comp (raySUnits Hplus (belowHp '' S_H) (belowHp '' T_H)).subtype).codRestrict
      (raySUnits H S_H T_H) fun t ↦ (hmem_iff t.1).2 t.2
  refine MulEquiv.ofBijective extHom ⟨?_, ?_⟩
  · intro t₁ t₂ h
    exact Subtype.ext (Units.ext (Subtype.ext (congrArg (fun z : raySUnits H S_H T_H ↦ (z.1 : H)) h)))
  · intro x
    -- Show `star x = x` because `x / star x` is a torsion element in `raySUnits H S_H T_H`!
    have hstar_below (w : New.FinPlace H) : belowHp (star w) = belowHp w := by
      apply HeightOneSpectrum.ext
      ext y
      change algebraMap (𝓞 Hplus) (𝓞 H) y ∈ (star w).asIdeal ↔ _
      rw [New.mem_star_place]
      have hst : star (algebraMap (𝓞 Hplus) (𝓞 H) y) = algebraMap (𝓞 Hplus) (𝓞 H) y :=
        Subtype.ext (New.mem_maximalRealSubfield_iff_star_eq.1 (y : Hplus).2)
      rw [hst]; rfl
    have hstar_val (w : New.FinPlace H) (z : H) :
        w.valuation H (star z) = (star w).valuation H z := by
      -- Compare on integers `z = a / b` via `New.mem_star_place`.
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 H) z
      have h_int (r : 𝓞 H) : w.intValuation (star r) = (star w).intValuation r := by
        by_cases hr : r = 0
        · simp [hr]
        · have hsr : star r ≠ 0 := fun h ↦ hr (by simpa using congrArg star h)
          rw [w.intValuation_if_neg hsr, (star w).intValuation_if_neg hr, WithZero.exp_inj, neg_inj]
          congr 1
          have hpow (n : ℕ) : star r ∈ w.asIdeal ^ n ↔ r ∈ (star w).asIdeal ^ n := by
            let eStar : 𝓞 H ≃+* 𝓞 H := RingEquiv.ofBijective (starRingEnd (𝓞 H)) star_involutive.bijective
            have hmap_eq : ∀ I : Ideal (𝓞 H), Ideal.comap (starRingEnd (𝓞 H)) I = Ideal.map eStar.toRingHom I := by
              intro I
              ext t
              rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective eStar.toRingHom eStar.surjective]
              constructor
              · intro ht; exact ⟨star t, ht, star_star t⟩
              · rintro ⟨s, hs, rfl⟩
                change star (star s) ∈ I
                rwa [star_star]
            have heq_ideal : Ideal.comap (starRingEnd (𝓞 H)) (w.asIdeal ^ n) = (star w).asIdeal ^ n := by
              rw [hmap_eq, Ideal.map_pow, ← hmap_eq]
              rfl
            rw [← heq_ideal]
            rfl
          have hle (n : ℕ) : w.intValuation (star r) ≤ WithZero.exp (-(n : ℤ)) ↔
              (star w).intValuation r ≤ WithZero.exp (-(n : ℤ)) := by
            rw [w.intValuation_le_pow_iff_mem, (star w).intValuation_le_pow_iff_mem, hpow]
          have h1 := hle ((Associates.mk (star w).asIdeal).count (Associates.mk (Ideal.span {r})).factors)
          have h2 := hle ((Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {star r})).factors)
          rw [w.intValuation_if_neg hsr, (star w).intValuation_if_neg hr, WithZero.exp_le_exp,
            WithZero.exp_le_exp] at h1 h2
          omega
      rw [star_div₀, map_div₀, map_div₀]
      have hst_a : star (algebraMap (𝓞 H) H a) = algebraMap (𝓞 H) H (star a) :=
        (New.coe_star_ringOfIntegers a).symm
      have hst_b : star (algebraMap (𝓞 H) H b) = algebraMap (𝓞 H) H (star b) :=
        (New.coe_star_ringOfIntegers b).symm
      rw [hst_a, hst_b, HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.valuation_of_algebraMap, h_int a, h_int b]
    have hstar_mem : star x.1 ∈ raySUnits H S_H T_H := by
      refine ⟨fun w hwT ↦ ?_, fun w hwST ↦ ?_⟩
      · have hswT : star w ∈ T_H := (hT_sat (star w)).2 (by
          change belowHp (star w) ∈ belowHp '' T_H
          rw [hstar_below]; exact ⟨w, hwT, rfl⟩)
        have h1 := x.2.1 (star w) hswT
        have h2 : Valued.v (((New.principalIdele (star x.1)).val w : New.LocField w) - 1) =
            w.valuation H (star ((x.1 : H) - 1)) := by
          have ha : ((New.principalIdele (star x.1)).val w : New.LocField w) - 1 =
              algebraMap H (New.LocField w) (star ((x.1 : H) - 1)) := by
            rw [star_sub, star_one, map_sub, map_one]; rfl
          rw [ha]
          exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _
        have h3 : Valued.v (((New.principalIdele x.1).val (star w) : New.LocField (star w)) - 1) =
            (star w).valuation H ((x.1 : H) - 1) := by
          have ha : ((New.principalIdele x.1).val (star w) : New.LocField (star w)) - 1 =
              algebraMap H (New.LocField (star w)) ((x.1 : H) - 1) := by
            rw [map_sub, map_one]; rfl
          rw [ha]
          exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (star w) _
        rw [h2, hstar_val, ← h3]
        exact h1
      · have hswST : star w ∉ S_H ∪ T_H := by
          rintro (hS' | hT')
          · exact hwST (Or.inl ((hS_sat w).2 (by
              change belowHp w ∈ belowHp '' S_H
              rw [← hstar_below]; exact ⟨star w, hS', rfl⟩)))
          · exact hwST (Or.inr ((hT_sat w).2 (by
              change belowHp w ∈ belowHp '' T_H
              rw [← hstar_below]; exact ⟨star w, hT', rfl⟩)))
        have h1 : (star w).valuation H (x.1 : H) = 1 :=
          (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (star w) (x.1 : H)).symm.trans
            (x.2.2 (star w) hswST)
        exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (star (x.1 : H))).trans
          ((hstar_val w (x.1 : H)).trans h1)
    let y : Hˣ := x.1 / star x.1
    have hy_mem : y ∈ raySUnits H S_H T_H := div_mem x.2 hstar_mem
    have hy_int : IsIntegral ℤ (y : H) := by
      refine (IsIntegralClosure.isIntegral_iff (A := 𝓞 H)).2 ?_
      refine HeightOneSpectrum.mem_integers_of_valuation_le_one H (y : H) fun w ↦ ?_
      by_cases hwS : w ∈ S_H
      · have hsw : star w = w := hS_fix w hwS (star w) (hstar_below w)
        have hval_y : (y : H) = (x.1 : H) / star (x.1 : H) := by simp [y, div_eq_mul_inv]
        rw [hval_y, map_div₀, hstar_val, hsw, div_self (by simp)]
      · by_cases hwT : w ∈ T_H
        · have h1 : w.valuation H (y : H) = 1 :=
            (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (y : H)).symm.trans
              (New.valued_eq_one_of_sub_one_lt_one (hy_mem.1 w hwT))
          exact h1.le
        · have h1 : w.valuation H (y : H) = 1 :=
            (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (y : H)).symm.trans
              (hy_mem.2 w (by simp [hwS, hwT]))
          exact h1.le
    have hy_arch (φ : H →+* ℂ) : ‖φ (y : H)‖ = 1 := by
      have hval_y : (y : H) = (x.1 : H) / star (x.1 : H) := by simp [y, div_eq_mul_inv]
      rw [hval_y, map_div₀, New.map_star_complex, norm_div, norm_star,
        div_self (norm_ne_zero_iff.2 ((map_ne_zero φ).2 x.1.ne_zero))]
    obtain ⟨n, hn, hpow⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one H ℂ hy_int hy_arch
    have hy_fin : IsOfFinOrder y := isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, Units.ext hpow⟩
    have hy1 : y = 1 := htf y hy_fin hy_mem
    have hx_star : star (x.1 : H) = (x.1 : H) :=
      (congrArg Units.val (div_eq_one.1 hy1)).symm
    have hx_real : (x.1 : H) ∈ Hplus := New.mem_maximalRealSubfield_iff_star_eq.2 hx_star
    let t : Hplusˣ := Units.mk0 ⟨(x.1 : H), hx_real⟩ fun h0 ↦ x.1.ne_zero (congrArg Subtype.val h0)
    have ht_ext : t.map Hplus.subtype = x.1 := Units.ext rfl
    exact ⟨⟨t, (hmem_iff t).1 (ht_ext.symm ▸ x.2)⟩, Subtype.ext ht_ext⟩

/-- **COMPLETE DKSW LEMMA 2.12–2.13 SMOOTHED & RAMIFIED-OR-INERT `Σ_c`-DEPLETED ANALYTIC CLASS
NUMBER FORMULA (Node `H5`, ALL primes including wildly ramified `v ∣ 2`):**
for EVERY finite abelian CM extension `H / F` (`U, c, U_plus`), EVERY finite set `Sc` of primes of
`F` with `c ∈ D_v` (ramified OR unramified, including `v ∣ 2`), EVERY finite set `T_F` of unramified
primes of `F` disjoint from `Sc` such that `raySUnits H S_H T_H` is torsion-free, and ANY infinite
place `w₀ : InfinitePlace H` (`v₀ := cmInfinitePlaceEquiv H w₀`):
1. `Additive (raySUnits H⁺ S_Hp T_Hp)` admits a `ℤ`-basis `b⁺` (and `Additive (raySUnits H S_H T_H)`
   admits a `ℤ`-basis `b`);
2. for EVERY such pair of `ℤ`-bases `(b⁺, b)`:
   * **`hreg`:** `logMinor H⁺ Subtype.val (fun j ↦ (b⁺ j).toMul.1) ≠ 0`;
   * **`hformula` (directly discharges `CMRayRegulator.cm_cone_card_of_smoothed_class_formula`!):**
     `val * (Nat.card Cl_{S_Hp}^{T_Hp}(H⁺) * |logMinor H⁺ b⁺|) = Nat.card Cl_{S_H}^{T_H}(H) * |logMinor H b|`;
3. **Regulator-free exact DKSW Lemma 2.12–2.13 identity:**
   `val * Nat.card Cl_{S_Hp}^{T_Hp}(H⁺) = Nat.card Cl_{S_H}^{T_H}(H) * 2 ^ (#S_H + #InfinitePlace H - 1)`,
   where `val := ‖∏_{ψ odd} ((∏_{v ∈ T_F} (1 - ψ(v) * N v)) * (∏_{v ∈ Sc} (1 - ψ(v))) * L_F(0, ψ))‖`.

Next consumer: `New.BrumerStark.CMRay.cm_cone_card_of_smoothed_class_formula` (`CMRayRegulator.lean`),
`New.BrumerStark.DyadicLayerIndex`, and `ERH.DKSWAtTwoInput` (`OddClasses.lean`). -/
theorem cm_smoothed_depleted_regulator_and_card_formula
    (U : OpenSubgroup Gal(New.Ω / F)) [U.toSubgroup.Normal] [New.IsProGalois U.toSubgroup H New.Ω]
    [IsMulCommutative (Gal(New.Ω / F) ⧸ U.toSubgroup)]
    {c : Gal(New.Ω / F) ⧸ U.toSubgroup} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (U_plus : OpenSubgroup Gal(New.Ω / F)) [U_plus.toSubgroup.Normal]
    [New.IsProGalois U_plus.toSubgroup (maximalRealSubfield H) New.Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    (Sc T_F : Finset (New.FinPlace F)) (hDisj : Disjoint Sc T_F)
    (hT_unr : ∀ v ∈ T_F, New.inertiaGroup Gal(New.Ω / F) (New.placeOver v) ≤ U.toSubgroup)
    (hSc_c : ∀ v ∈ Sc, c ∈ (New.decompGroup Gal(New.Ω / F) (New.placeOver v)).map (QuotientGroup.mk' U.toSubgroup))
    (htf : ∀ ζ : Hˣ, IsOfFinOrder ζ →
      ζ ∈ raySUnits H {w : New.FinPlace H | w.below F ∈ Sc} {w : New.FinPlace H | w.below F ∈ T_F} →
      ζ = 1)
    (w₀ : NumberField.InfinitePlace H) :
    let Hplus := maximalRealSubfield H
    let S_H : Set (New.FinPlace H) := {w : New.FinPlace H | w.below F ∈ Sc}
    let T_H : Set (New.FinPlace H) := {w : New.FinPlace H | w.below F ∈ T_F}
    let S_Hp : Set (New.FinPlace Hplus) := {w : New.FinPlace Hplus | w.below F ∈ Sc}
    let T_Hp : Set (New.FinPlace Hplus) := {w : New.FinPlace Hplus | w.below F ∈ T_F}
    let _ : Fintype S_H := (finite_places_above_finset (K := F) (L := H) Sc).fintype
    let _ : Fintype S_Hp := (finite_places_above_finset (K := F) (L := Hplus) Sc).fintype
    let _ : Finite (Gal(New.Ω / F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
    let val : ℝ :=
      ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ((∏ v ∈ T_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
            (∏ v ∈ Sc, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖
    let v₀ : NumberField.InfinitePlace Hplus := cmInfinitePlaceEquiv H w₀
    Nonempty (Module.Basis {i : S_Hp ⊕ NumberField.InfinitePlace Hplus // i ≠ Sum.inr v₀} ℤ
        (Additive (raySUnits Hplus S_Hp T_Hp))) ∧
    Nonempty (Module.Basis {i : S_H ⊕ NumberField.InfinitePlace H // i ≠ Sum.inr w₀} ℤ
        (Additive (raySUnits H S_H T_H))) ∧
    (∀ (b_plus : Module.Basis {i : S_Hp ⊕ NumberField.InfinitePlace Hplus // i ≠ Sum.inr v₀} ℤ
          (Additive (raySUnits Hplus S_Hp T_Hp)))
       (b_H : Module.Basis {i : S_H ⊕ NumberField.InfinitePlace H // i ≠ Sum.inr w₀} ℤ
          (Additive (raySUnits H S_H T_H))),
      logMinor Hplus Subtype.val (fun j ↦ (b_plus j).toMul.1) ≠ 0 ∧
      val * ((Nat.card (New.IdeleRayClassGroup Hplus S_Hp T_Hp) : ℝ) *
          |logMinor Hplus Subtype.val (fun j ↦ (b_plus j).toMul.1)|) =
        (Nat.card (New.IdeleRayClassGroup H S_H T_H) : ℝ) *
          |logMinor H Subtype.val (fun j ↦ (b_H j).toMul.1)|) ∧
    val * (Nat.card (New.IdeleRayClassGroup Hplus S_Hp T_Hp) : ℝ) =
      (Nat.card (New.IdeleRayClassGroup H S_H T_H) : ℝ) *
        (2 : ℝ) ^ (Fintype.card S_H + Fintype.card (NumberField.InfinitePlace H) - 1) := by
  intro Hplus S_H T_H S_Hp T_Hp hFinSH hFinSHp hFinG hFintypeHom val v₀
  have hTH_fin : T_H.Finite := finite_places_above_finset (K := F) (L := H) T_F
  have hTHp_fin : T_Hp.Finite := finite_places_above_finset (K := F) (L := Hplus) T_F
  have hDisj_H : Disjoint S_H T_H := Set.disjoint_left.2 fun w hwS hwT ↦
    Finset.disjoint_left.1 hDisj hwS hwT
  have hDisj_Hp : Disjoint S_Hp T_Hp := Set.disjoint_left.2 fun w hwS hwT ↦
    Finset.disjoint_left.1 hDisj hwS hwT
  -- Image identities `belowHp '' S_H = S_Hp` and `belowHp '' T_H = T_Hp`.
  let belowHp := FinPlace.below Hplus (L := H)
  have hSH_img : belowHp '' S_H = S_Hp := by
    ext wp
    constructor
    · rintro ⟨w, hw, rfl⟩
      change (w.below Hplus).below F ∈ Sc
      rw [below_below_eq]; exact hw
    · intro hwp
      obtain ⟨w, hw⟩ := exists_finPlace_below (L := H) wp
      have hw' : belowHp w = wp := hw
      exact ⟨w, by
        change w.below F ∈ Sc
        rw [← below_below_eq (M := Hplus)]
        exact hw.symm ▸ hwp, hw'⟩
  have hTH_img : belowHp '' T_H = T_Hp := by
    ext wp
    constructor
    · rintro ⟨w, hw, rfl⟩
      change (w.below Hplus).below F ∈ T_F
      rw [below_below_eq]; exact hw
    · intro hwp
      obtain ⟨w, hw⟩ := exists_finPlace_below (L := H) wp
      have hw' : belowHp w = wp := hw
      exact ⟨w, by
        change w.below F ∈ T_F
        rw [← below_below_eq (M := Hplus)]
        exact hw.symm ▸ hwp, hw'⟩
  have hS_sat : ∀ w : New.FinPlace H, w ∈ S_H ↔ belowHp w ∈ belowHp '' S_H := fun w ↦ by
    rw [hSH_img]
    change w.below F ∈ Sc ↔ (w.below Hplus).below F ∈ Sc
    rw [below_below_eq]
  have hT_sat : ∀ w : New.FinPlace H, w ∈ T_H ↔ belowHp w ∈ belowHp '' T_H := fun w ↦ by
    rw [hTH_img]
    change w.below F ∈ T_F ↔ (w.below Hplus).below F ∈ T_F
    rw [below_below_eq]
  have hS_fix : ∀ w ∈ S_H, ∀ w' : New.FinPlace H, belowHp w' = belowHp w → w' = w := by
    intro w hw w' hw'
    have hwF : w.below F ∈ Sc := hw
    have hw'F : w'.below F = w.below F := by
      rw [← below_below_eq (M := Hplus) w', ← below_below_eq (M := Hplus) w]
      exact congrArg (FinPlace.below F) hw'
    exact (fibre_bij_and_ef_two_of_conj_mem_decomp U U_plus hU_plus (hSc_c (w.below F) hwF)).1
      w' w hw'F rfl hw'
  have hS_ef : ∀ w ∈ S_H,
      w.asIdeal.ramificationIdx (𝓞 Hplus) * w.asIdeal.inertiaDeg (𝓞 Hplus) = 2 := fun w hw ↦
    (fibre_bij_and_ef_two_of_conj_mem_decomp U U_plus hU_plus (hSc_c (w.below F) hw)).2 w rfl
  -- Torsion-freeness descends to `raySUnits Hplus S_Hp T_Hp` via `cmRaySUnitsEquiv`.
  let eUnits : raySUnits Hplus S_Hp T_Hp ≃* raySUnits H S_H T_H :=
    (MulEquiv.subgroupCongr (by rw [hSH_img, hTH_img])).symm.trans
      (cmRaySUnitsEquiv hS_fix hS_sat hT_sat htf)
  have htf_Hp : ∀ ζ : Hplusˣ, IsOfFinOrder ζ → ζ ∈ raySUnits Hplus S_Hp T_Hp → ζ = 1 := by
    intro ζ hfin hmem
    have hfinH : IsOfFinOrder (eUnits ⟨ζ, hmem⟩).1 := by
      obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
      refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩
      have h1 : (⟨ζ, hmem⟩ : raySUnits Hplus S_Hp T_Hp) ^ n = 1 := Subtype.ext hpow
      have h2 : (eUnits ⟨ζ, hmem⟩) ^ n = 1 := by rw [← map_pow, h1, map_one]
      exact congrArg Subtype.val h2
    have h1 : (eUnits ⟨ζ, hmem⟩).1 = 1 := htf _ hfinH (eUnits ⟨ζ, hmem⟩).2
    have h2 : eUnits ⟨ζ, hmem⟩ = eUnits 1 := by
      rw [map_one]
      exact Subtype.ext h1
    exact congrArg Subtype.val (eUnits.injective h2)
  -- Apply Section 2 (`exists_basis_raySUnits_and_card_mul_logMinor`) on BOTH `H` and `Hplus`!
  obtain ⟨hB_Hp, hF_Hp⟩ := exists_basis_raySUnits_and_card_mul_logMinor Hplus hTHp_fin hDisj_Hp htf_Hp v₀
  obtain ⟨hB_H, hF_H⟩ := exists_basis_raySUnits_and_card_mul_logMinor H hTH_fin hDisj_H htf w₀
  -- Step A: `S_H ≃ S_Hp` via `w ↦ w.below Hplus`, and log-product ratio vs ramification indices.
  let eS : S_H ≃ S_Hp :=
    Equiv.ofBijective (fun w : S_H ↦ (⟨belowHp w.1, by rw [← hSH_img]; exact ⟨w.1, w.2, rfl⟩⟩ : S_Hp))
      ⟨fun w₁ w₂ h ↦ Subtype.ext (hS_fix w₂.1 w₂.2 w₁.1 (congrArg Subtype.val h)),
       fun wp ↦ by
         have hmem : wp.1 ∈ belowHp '' S_H := hSH_img.symm ▸ wp.2
         obtain ⟨w, hw, hw_eq⟩ := hmem
         exact ⟨⟨w, hw⟩, Subtype.ext hw_eq⟩⟩
  have hlog_S_ratio :
      (∏ w : S_H, (w.1.asIdeal.ramificationIdx (𝓞 Hplus) : ℝ)) * (∏ w : S_H, Real.log (w.1.q : ℝ)) =
        (2 : ℝ) ^ Fintype.card S_H * (∏ wp : S_Hp, Real.log (wp.1.q : ℝ)) := by
    rw [← Finset.prod_mul_distrib, ← eS.prod_comp (fun wp : S_Hp ↦ Real.log (wp.1.q : ℝ))]
    have htwo : (2 : ℝ) ^ Fintype.card S_H = ∏ _w : S_H, (2 : ℝ) := by simp
    rw [htwo, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hq : w.1.q = (belowHp w.1).q ^ w.1.asIdeal.inertiaDeg (𝓞 Hplus) := by
      have : w.1.asIdeal.LiesOver (belowHp w.1).asIdeal := ⟨rfl⟩
      exact (Ideal.absNorm_pow_inertiaDeg (belowHp w.1).asIdeal w.1.asIdeal).symm
    have hlog_w : Real.log (w.1.q : ℝ) =
        (w.1.asIdeal.inertiaDeg (𝓞 Hplus) : ℝ) * Real.log ((belowHp w.1).q : ℝ) := by
      rw [hq, Nat.cast_pow, Real.log_pow]
    have hef : ((w.1.asIdeal.ramificationIdx (𝓞 Hplus) : ℝ) *
        (w.1.asIdeal.inertiaDeg (𝓞 Hplus) : ℝ)) = 2 := by
      exact_mod_cast hS_ef w.1 w.2
    change (w.1.asIdeal.ramificationIdx (𝓞 Hplus) : ℝ) * Real.log (w.1.q : ℝ) =
      2 * Real.log ((belowHp w.1).q : ℝ)
    rw [hlog_w, ← mul_assoc, hef]
  -- Step B: Ramified-or-inert `Σ_c`-depletion norm identity from `AnalyticClassNumberMinus`.
  have hdepl_norm :
      ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ∏ v ∈ Sc, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)‖ *
        (∏ w : S_H, (w.1.asIdeal.ramificationIdx (𝓞 Hplus) : ℝ)) =
      (2 : ℝ) ^ Fintype.card S_H := by
    have hprod_C :
        (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
            ∏ v ∈ Sc, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
          (∏ w : S_H, (w.1.asIdeal.ramificationIdx (𝓞 Hplus) : ℂ)) =
        (2 : ℂ) ^ Fintype.card S_H := by
      rw [Finset.prod_comm]
      have hcard_sum : Fintype.card S_H = ∑ v ∈ Sc, {u : New.FinPlace H | u.below F = v}.ncard := by
        have h1 : Fintype.card S_H = (finite_places_above_finset (K := F) (L := H) Sc).toFinset.card :=
          (Set.Finite.card_toFinset _).symm
        rw [h1, Finset.card_eq_sum_card_fiberwise (f := fun u : New.FinPlace H ↦ u.below F) (t := Sc)
          (fun u hu ↦ (Set.Finite.mem_toFinset (finite_places_above_finset (K := F) (L := H) Sc)).1 hu)]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have heq : (finite_places_above_finset (K := F) (L := H) Sc).toFinset.filter (fun u ↦ u.below F = v) =
            (finite_places_above_one (K := F) (L := H) v).toFinset := by
          ext u; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hv, h⟩⟩
        rw [heq, ← Set.ncard_coe_finset]; simp
      have hram_fiber : (∏ w : S_H, (w.1.asIdeal.ramificationIdx (𝓞 Hplus) : ℂ)) =
          ∏ v ∈ Sc, ∏ w ∈ (finite_places_above_one (K := F) (L := H) v).toFinset,
            (w.asIdeal.ramificationIdx (𝓞 Hplus) : ℂ) := by
        have hcoe : (∏ w : S_H, (w.1.asIdeal.ramificationIdx (𝓞 Hplus) : ℂ)) =
            ∏ w ∈ (finite_places_above_finset (K := F) (L := H) Sc).toFinset,
              (w.asIdeal.ramificationIdx (𝓞 Hplus) : ℂ) := by
          rw [← Finset.prod_coe_sort (finite_places_above_finset (K := F) (L := H) Sc).toFinset]
          refine Finset.prod_bij (fun w _ ↦ (⟨w.1, (Set.Finite.mem_toFinset _).2 w.2⟩ :
              (finite_places_above_finset (K := F) (L := H) Sc).toFinset))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Subtype.ext (congrArg
              (fun z : (finite_places_above_finset (K := F) (L := H) Sc).toFinset ↦ z.1) h))
            (fun w _ ↦ ⟨⟨w.1, (Set.Finite.mem_toFinset _).1 w.2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hcoe, ← Finset.prod_fiberwise_of_maps_to (g := fun u : New.FinPlace H ↦ u.below F) (t := Sc)
          (fun u hu ↦ (Set.Finite.mem_toFinset (finite_places_above_finset (K := F) (L := H) Sc)).1 hu)]
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        congr 1
        ext u; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hv, h⟩⟩
      rw [hram_fiber, ← Finset.prod_mul_distrib, hcard_sum, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      exact prod_odd_depletion_mul_ramificationIdx_eq_two_pow U hc2 hc1 U_plus hU_plus (hSc_c v hv)
    have hnorm := congrArg norm hprod_C
    rw [norm_mul, norm_pow, Complex.norm_ofNat] at hnorm
    have hram_norm : ‖∏ w : S_H, (w.1.asIdeal.ramificationIdx (𝓞 Hplus) : ℂ)‖ =
        ∏ w : S_H, (w.1.asIdeal.ramificationIdx (𝓞 Hplus) : ℝ) := by
      rw [norm_prod]
      exact Finset.prod_congr rfl fun w _ ↦ Complex.norm_natCast _
    rwa [hram_norm] at hnorm
  have hdepl_log :
      ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ∏ v ∈ Sc, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)‖ *
        (∏ wp : S_Hp, Real.log (wp.1.q : ℝ)) =
      ∏ w : S_H, Real.log (w.1.q : ℝ) := by
    have hram_pos : (0 : ℝ) < ∏ w : S_H, (w.1.asIdeal.ramificationIdx (𝓞 Hplus) : ℝ) :=
      Finset.prod_pos fun w _ ↦ Nat.cast_pos.2 (w.1.asIdeal.ramificationIdx_pos (𝓞 Hplus))
    apply mul_left_cancel₀ hram_pos.ne'
    calc (∏ w : S_H, (w.1.asIdeal.ramificationIdx (𝓞 Hplus) : ℝ)) *
            (‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
                ∏ v ∈ Sc, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)‖ *
              (∏ wp : S_Hp, Real.log (wp.1.q : ℝ)))
        = (‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
              ∏ v ∈ Sc, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)‖ *
            (∏ w : S_H, (w.1.asIdeal.ramificationIdx (𝓞 Hplus) : ℝ))) *
            (∏ wp : S_Hp, Real.log (wp.1.q : ℝ)) := by ring
      _ = (2 : ℝ) ^ Fintype.card S_H * (∏ wp : S_Hp, Real.log (wp.1.q : ℝ)) := by rw [hdepl_norm]
      _ = _ := hlog_S_ratio.symm
  -- Step C: Smoothed `L(0, ψ)` norm identity from `AbelianClassNumberMinus.smoothed_prod_odd_artinHeckeL_zero_mul_eq`.
  have hsmooth_norm :
      ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ((∏ v ∈ T_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ *
        (∏ w ∈ hTHp_fin.toFinset, ((w.q : ℝ) - 1)) =
      (∏ w ∈ hTH_fin.toFinset, ((w.q : ℝ) - 1)) *
        ((2 : ℝ) ^ Module.finrank ℚ Hplus * (relativeClassNumber H : ℝ) /
          ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ))) := by
    obtain ⟨wT, wTp, hbelow, hsm⟩ :=
      smoothed_prod_odd_artinHeckeL_zero_mul_eq (F := F) (H := H) U c U_plus hU_plus T_F hT_unr
    have hnorm := congrArg norm hsm
    rw [norm_mul, norm_mul, Complex.norm_real] at hnorm
    have hrel_nonneg : 0 ≤ (2 : ℝ) ^ Module.finrank ℚ Hplus * (relativeClassNumber H : ℝ) /
        ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ)) := by positivity
    rw [Real.norm_of_nonneg hrel_nonneg] at hnorm
    have hnorm_fac {L : Type} [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
        (wL : New.FinPlace F → New.FinPlace L) (hwL : ∀ v ∈ T_F, (wL v).below F = v) :
        ‖∏ v ∈ T_F, (1 - (v.q : ℂ) ^ (wL v).asIdeal.inertiaDeg (𝓞 F)) ^
            {u : New.FinPlace L | u.below F = v}.ncard‖ =
          ∏ u ∈ (finite_places_above_finset (K := F) (L := L) T_F).toFinset, ((u.q : ℝ) - 1) := by
      rw [norm_prod, prod_q_sub_one_above T_F wL hwL]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      rw [norm_pow]
      congr 1
      have h1 : (1 - (v.q : ℂ) ^ (wL v).asIdeal.inertiaDeg (𝓞 F)) =
          (((1 - (v.q : ℝ) ^ (wL v).asIdeal.inertiaDeg (𝓞 F)) : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, Complex.norm_real, Real.norm_eq_abs]
      have hgt : (1 : ℝ) < (v.q : ℝ) ^ (wL v).asIdeal.inertiaDeg (𝓞 F) :=
        one_lt_pow₀ (by exact_mod_cast v.one_lt_q) ((wL v).asIdeal.inertiaDeg_pos (𝓞 F)).ne'
      rw [abs_of_neg (by linarith)]
      ring
    rw [hnorm_fac wTp (fun v hv ↦ (hbelow v hv).2),
      hnorm_fac wT (fun v hv ↦ (hbelow v hv).1)] at hnorm
    exact hnorm
  -- Step D: Factor `val` as `‖smoothed L(0)‖ * ‖Σ_c depletion‖`.
  have hval_split : val =
      ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ((∏ v ∈ T_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ *
      ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ∏ v ∈ Sc, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)‖ := by
    dsimp only [val]
    rw [← norm_mul, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun ψ _ ↦ by ring
  -- Step E: Compare `(h_H R_H / w_H)` and `(h_{H⁺} R_{H⁺} / w_{H⁺})`.
  have hreg_ratio :
      ((NumberField.classNumber H : ℝ) * NumberField.Units.regulator H /
          (NumberField.Units.torsionOrder H : ℝ)) =
        ((2 : ℝ) ^ Module.finrank ℚ Hplus * (relativeClassNumber H : ℝ) /
          ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ))) *
        ((NumberField.classNumber Hplus : ℝ) * NumberField.Units.regulator Hplus /
          (NumberField.Units.torsionOrder Hplus : ℝ)) := by
    have hreg := regulator_cm_eq H
    have hw_Hp : NumberField.Units.torsionOrder Hplus = 2 :=
      torsionOrder_eq_two_of_isTotallyReal Hplus
    have hcl : (NumberField.classNumber H : ℝ) =
        (NumberField.classNumber Hplus : ℝ) * (relativeClassNumber H : ℝ) := by
      exact_mod_cast classNumber_eq_mul_relativeClassNumber H
    have hd_pos : 0 < Module.finrank ℚ Hplus := Module.finrank_pos
    have hpow2 : (2 : ℝ) ^ Module.finrank ℚ Hplus = 2 * (2 : ℝ) ^ (Module.finrank ℚ Hplus - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd_pos]
    have hQ : (hasseUnitIndex H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hasseUnitIndex_pos H).ne'
    have hw : (NumberField.Units.torsionOrder H : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (NumberField.Units.torsionOrder_ne_zero H)
    rw [hreg, hw_Hp, hcl, hpow2]
    push_cast
    field_simp [hQ, hw]
    ring
  -- Assemble the `hreg` and `hformula` statements for EVERY pair of bases `(b_plus, b_H)`!
  have hmain : ∀ (b_plus : Module.Basis {i : S_Hp ⊕ NumberField.InfinitePlace Hplus // i ≠ Sum.inr v₀} ℤ
          (Additive (raySUnits Hplus S_Hp T_Hp)))
      (b_H : Module.Basis {i : S_H ⊕ NumberField.InfinitePlace H // i ≠ Sum.inr w₀} ℤ
          (Additive (raySUnits H S_H T_H))),
      logMinor Hplus Subtype.val (fun j ↦ (b_plus j).toMul.1) ≠ 0 ∧
      val * ((Nat.card (New.IdeleRayClassGroup Hplus S_Hp T_Hp) : ℝ) *
          |logMinor Hplus Subtype.val (fun j ↦ (b_plus j).toMul.1)|) =
        (Nat.card (New.IdeleRayClassGroup H S_H T_H) : ℝ) *
          |logMinor H Subtype.val (fun j ↦ (b_H j).toMul.1)| := by
    intro b_plus b_H
    obtain ⟨hreg_ne, hHp⟩ := hF_Hp b_plus
    obtain ⟨_, hH⟩ := hF_H b_H
    refine ⟨hreg_ne, ?_⟩
    rw [hHp, hH, hval_split]
    calc (‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
            ((∏ v ∈ T_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
              New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ *
          ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
            ∏ v ∈ Sc, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)‖) *
          ((NumberField.classNumber Hplus : ℝ) * NumberField.Units.regulator Hplus /
              (NumberField.Units.torsionOrder Hplus : ℝ) *
            (∏ w ∈ hTHp_fin.toFinset, ((w.q : ℝ) - 1)) *
            (∏ wp : S_Hp, Real.log (wp.1.q : ℝ)))
        = (‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
              ((∏ v ∈ T_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
                New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ *
            (∏ w ∈ hTHp_fin.toFinset, ((w.q : ℝ) - 1))) *
          (‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
              ∏ v ∈ Sc, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)‖ *
            (∏ wp : S_Hp, Real.log (wp.1.q : ℝ))) *
          ((NumberField.classNumber Hplus : ℝ) * NumberField.Units.regulator Hplus /
            (NumberField.Units.torsionOrder Hplus : ℝ)) := by ring
      _ = ((∏ w ∈ hTH_fin.toFinset, ((w.q : ℝ) - 1)) *
            ((2 : ℝ) ^ Module.finrank ℚ Hplus * (relativeClassNumber H : ℝ) /
              ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ)))) *
          (∏ w : S_H, Real.log (w.1.q : ℝ)) *
          ((NumberField.classNumber Hplus : ℝ) * NumberField.Units.regulator Hplus /
            (NumberField.Units.torsionOrder Hplus : ℝ)) := by rw [hsmooth_norm, hdepl_log]
      _ = (((2 : ℝ) ^ Module.finrank ℚ Hplus * (relativeClassNumber H : ℝ) /
              ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ))) *
            ((NumberField.classNumber Hplus : ℝ) * NumberField.Units.regulator Hplus /
              (NumberField.Units.torsionOrder Hplus : ℝ))) *
          (∏ w ∈ hTH_fin.toFinset, ((w.q : ℝ) - 1)) *
          (∏ w : S_H, Real.log (w.1.q : ℝ)) := by ring
      _ = _ := by rw [← hreg_ratio]
  -- Step F: Deduce the closed-form regulator-free identity by comparing `|logMinor H|` and `|logMinor Hplus|`
  -- on the common basis `b_H := (b_plus.map eUnits.toAdditive.toIntLinearEquiv).reindex eRows`!
  refine ⟨hB_Hp, hB_H, hmain, ?_⟩
  obtain ⟨b_plus⟩ := hB_Hp
  let eRowsSum : S_H ⊕ NumberField.InfinitePlace H ≃ S_Hp ⊕ NumberField.InfinitePlace Hplus :=
    Equiv.sumCongr eS (cmInfinitePlaceEquiv H)
  have heRows_w₀ : eRowsSum (Sum.inr w₀) = Sum.inr v₀ := rfl
  let eRows : {i : S_H ⊕ NumberField.InfinitePlace H // i ≠ Sum.inr w₀} ≃
      {i : S_Hp ⊕ NumberField.InfinitePlace Hplus // i ≠ Sum.inr v₀} :=
    { toFun := fun i ↦ ⟨eRowsSum i.1, fun h ↦ i.2 (eRowsSum.injective (h.trans heRows_w₀.symm))⟩
      invFun := fun i ↦ ⟨eRowsSum.symm i.1, fun h ↦ i.2 (by
        have h1 := congrArg eRowsSum h
        rwa [Equiv.apply_symm_apply, heRows_w₀] at h1)⟩
      left_inv := fun i ↦ Subtype.ext (eRowsSum.symm_apply_apply i.1)
      right_inv := fun i ↦ Subtype.ext (eRowsSum.apply_symm_apply i.1) }
  let b_H : Module.Basis {i : S_H ⊕ NumberField.InfinitePlace H // i ≠ Sum.inr w₀} ℤ
      (Additive (raySUnits H S_H T_H)) :=
    (b_plus.map eUnits.toAdditive.toIntLinearEquiv).reindex eRows.symm
  have hlog_double (i : S_H ⊕ NumberField.InfinitePlace H) (t : raySUnits Hplus S_Hp T_Hp) :
      placeLog H i (eUnits t).1 = 2 * placeLog Hplus (eRowsSum i) t.1 := by
    have ht_coe : ((eUnits t).1 : H) = algebraMap Hplus H (t.1 : Hplus) := rfl
    cases i with
    | inl w =>
      change Real.log (NumberField.FinitePlace.equivHeightOneSpectrum.symm w.1 ((eUnits t).1 : H)) =
        2 * Real.log (NumberField.FinitePlace.equivHeightOneSpectrum.symm (belowHp w.1) (t.1 : Hplus))
      rw [ht_coe, NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap (belowHp w.1) w.1,
        hS_ef w.1 w.2, Real.log_pow]
      norm_num
    | inr w =>
      let v := cmInfinitePlaceEquiv H w
      have hw_mult : w.mult = 2 := NumberField.InfinitePlace.mult_isComplex ⟨w, IsTotallyComplex.isComplex w⟩
      have hv_mult : v.mult = 1 := NumberField.InfinitePlace.mult_isReal ⟨v, IsTotallyReal.isReal v⟩
      change (w.mult : ℝ) * Real.log (w ((eUnits t).1 : H)) = 2 * ((v.mult : ℝ) * Real.log (v (t.1 : Hplus)))
      rw [ht_coe, hw_mult, hv_mult]
      have hv_eq : w (algebraMap Hplus H (t.1 : Hplus)) = v (t.1 : Hplus) := rfl
      rw [hv_eq]
      norm_num
  have hminor_eq : logMinor H Subtype.val (fun j ↦ (b_H j).toMul.1) =
      (2 : ℝ) ^ (Fintype.card S_H + Fintype.card (NumberField.InfinitePlace H) - 1) *
        logMinor Hplus Subtype.val (fun j ↦ (b_plus j).toMul.1) := by
    unfold logMinor
    have hcard_rows : Fintype.card {i : S_H ⊕ NumberField.InfinitePlace H // i ≠ Sum.inr w₀} =
        Fintype.card S_H + Fintype.card (NumberField.InfinitePlace H) - 1 := by
      simp [Fintype.card_subtype_compl]
    let A_Hp : Matrix {i : S_H ⊕ NumberField.InfinitePlace H // i ≠ Sum.inr w₀}
        {i : S_H ⊕ NumberField.InfinitePlace H // i ≠ Sum.inr w₀} ℝ :=
      Matrix.of fun i j ↦ placeLog Hplus (eRows i).1 (b_plus (eRows j)).toMul.1
    have hmat_smul : (Matrix.of fun (i j : {i : S_H ⊕ NumberField.InfinitePlace H // i ≠ Sum.inr w₀}) ↦
          placeLog H i.1 (b_H j).toMul.1) = (2 : ℝ) • A_Hp := by
      ext i j
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, A_Hp]
      have hbHj : (b_H j).toMul = eUnits (b_plus (eRows j)).toMul := by
        simp only [b_H, Basis.reindex_apply, Equiv.symm_symm, Basis.map_apply]
        rfl
      rw [hbHj]
      exact hlog_double i.1 (b_plus (eRows j)).toMul
    have hdet_A : A_Hp.det = (Matrix.of fun (i j : {i : S_Hp ⊕ NumberField.InfinitePlace Hplus // i ≠ Sum.inr v₀}) ↦
        placeLog Hplus i.1 (b_plus j).toMul.1).det := by
      have hre : A_Hp = Matrix.reindex eRows.symm eRows.symm
          (Matrix.of fun i j ↦ placeLog Hplus i.1 (b_plus j).toMul.1) := by
        ext i j; simp [A_Hp]
      rw [hre, Matrix.det_reindex_self]
    rw [hmat_smul, Matrix.det_smul, hcard_rows, hdet_A]
  obtain ⟨hreg_ne, hform⟩ := hmain b_plus b_H
  rw [hminor_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card S_H +
      Fintype.card (NumberField.InfinitePlace H) - 1))] at hform
  have habs_ne : |logMinor Hplus Subtype.val (fun j ↦ (b_plus j).toMul.1)| ≠ 0 := abs_ne_zero.2 hreg_ne
  apply mul_right_cancel₀ habs_ne
  linarith

end AbelianCMSmoothedRegulator

end New.BrumerStark
