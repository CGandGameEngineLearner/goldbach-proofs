-- Adapted from community proof Conjectures.LanglandsBridges.V4AdelicTorusCharacterWeilTraces.GL1NormAndReciprocity.
-- Source revision 320bd10fe89b69df796163865f1c9823acce835a, original SHA256 f8e057053fed4190080897213870fcb7f09a1e2e4127012d6081429b150d2c55.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4WeilTraceDegreeUntwisting.GlobalNormCenterBase
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1LocalFiltration
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1ReciprocityBridge

/-!
Reciprocity character bridge and Galois place transitivity for GL1:
1. `placeEquiv`: equivalence between `GlobalFunctionFieldPlace k₀ F` and
   `{v : ValuationSubring F // IsDiscreteValuationRing v}`.
2. `isOpen_restrict_lt`: open ball `{z : K | Valued.v.restrict z < γ}` in any valued field.
3. `exists_localEmbed_self`: continuous embedding `v.localField →+* (W pv).valuation.Completion`
   respecting `algebraMap`, `localUnits`, and `base`.
4. `reciprocityChar_of_finite_galois`: turns any finite-image Galois character
   `η : Aut F →* k_algˣ` into a locally constant idele class character matching
   `η` on Frobenius lifts at all unramified places via `V4TorusGlobalWeilReciprocity`.
5. `galois_place_transitive`: for any finite Galois extension `E / F` of global
   function fields, `Gal(E/F)` acts transitively on places of `E` above a place `v` of `F`.
-/

namespace GL1NormAndReciprocity
noncomputable section

open Filter Topology
open scoped Classical
open LB4Liuxiv
open LB4Liuxiv.FunctionFieldWeakApproximation
open LB4Liuxiv.FunctionFieldIdeleTopology
open LB4Liuxiv.FunctionFieldIdeleDivisor
open GL1LocalFiltration
open GL1ReciprocityBridge
open V4WTDU.GlobalNormCenter

section PlaceEquivAndLocalEmbed

/-- Equivalence between `GlobalFunctionFieldPlace k₀ F` and DVR valuation subrings of `F`. -/
def placeEquiv {k₀ F : Type*} [Field k₀] [Field F] [Algebra k₀ F] [Algebra (RatFunc k₀) F]
    (h : IsGlobalFunctionField k₀ F) :
    GlobalFunctionFieldPlace k₀ F ≃ {v : ValuationSubring F // IsDiscreteValuationRing v} where
  toFun v := ⟨v.valSubring, LB4Liuxiv.isDiscreteValuationRing v h⟩
  invFun v :=
    { valSubring := v.val
      ne_top := by
        intro htop
        have : IsDiscreteValuationRing v.val := v.property
        obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.val
        have hπ0 : (π : F) ≠ 0 := fun e => hπ.ne_zero (Subtype.ext e)
        have hmem : (π : F)⁻¹ ∈ v.val := (SetLike.ext_iff.mp htop (π : F)⁻¹).mpr trivial
        apply hπ.not_isUnit
        exact isUnit_of_dvd_one ⟨⟨(π : F)⁻¹, hmem⟩, Subtype.ext (mul_inv_cancel₀ hπ0).symm⟩
      isTrivialOn := by
        have : Finite k₀ := h.1
        infer_instance }
  left_inv v := GlobalFunctionFieldPlace.ext_valSubring rfl
  right_inv v := Subtype.ext rfl

theorem placeEquiv_valSubring {k₀ F : Type*} [Field k₀] [Field F] [Algebra k₀ F]
    [Algebra (RatFunc k₀) F] (h : IsGlobalFunctionField k₀ F)
    (v : GlobalFunctionFieldPlace k₀ F) :
    (placeEquiv h v).val = v.valSubring := rfl

/-- Open ball `{z : K | Valued.v.restrict z < γ}` is open in any valued field `K`. -/
theorem isOpen_restrict_lt {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    [Valued K Γ₀] (γ : (Valued.v (R := K)).ValueGroup₀ˣ) :
    IsOpen {z : K | Valued.v.restrict z < γ.val} := by
  rw [isOpen_iff_mem_nhds]
  intro z₀ hz₀
  have h0 : {w : K | Valued.v.restrict w < γ.val} ∈ 𝓝 (0 : K) :=
    (Valued.hasBasis_nhds_zero K Γ₀).mem_of_mem (i := γ) trivial
  have hshift : (fun z : K => z - z₀) ⁻¹' {w : K | Valued.v.restrict w < γ.val} ∈ 𝓝 z₀ :=
    (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by simpa using h0)
  refine Filter.mem_of_superset hshift fun z hz => ?_
  have hdecomp : z = (z - z₀) + z₀ := by ring
  rw [Set.mem_ofPred_eq, hdecomp]
  exact (Valued.v.restrict.map_add _ _).trans_lt (max_lt hz hz₀)

/-- Non-archimedean unit ball `{w : Kˣ | Valued.v.restrict (w - 1) < γ}` for `γ ≤ 1`
is a multiplicative subgroup of `Kˣ`. -/
def unitBallSubgroup {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    [Valued K Γ₀] (γ : (Valued.v (R := K)).ValueGroup₀ˣ) (hγ : γ.val ≤ 1) :
    Subgroup Kˣ where
  carrier := {w : Kˣ | Valued.v.restrict (w.val - 1) < γ.val}
  one_mem' := by
    change Valued.v.restrict ((1 : K) - 1) < γ.val
    rw [sub_self, map_zero]
    exact zero_lt_iff.mpr γ.ne_zero
  mul_mem' {a b} ha hb := by
    change Valued.v.restrict (a.val * b.val - 1) < γ.val
    have hsplit : a.val * b.val - 1 = (a.val - 1) * (b.val - 1) + (a.val - 1) + (b.val - 1) := by ring
    rw [hsplit]
    have ha' : Valued.v.restrict (a.val - 1) < γ.val := ha
    have hb' : Valued.v.restrict (b.val - 1) < γ.val := hb
    have hprod : Valued.v.restrict ((a.val - 1) * (b.val - 1)) < γ.val := by
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le (hb'.le.trans hγ)).trans_lt ha'
    exact (Valued.v.restrict.map_add _ _).trans_lt
      (max_lt ((Valued.v.restrict.map_add _ _).trans_lt (max_lt hprod ha')) hb')
  inv_mem' {a} ha := by
    change Valued.v.restrict (a⁻¹.val - 1) < γ.val
    have ha' : Valued.v.restrict (a.val - 1) < γ.val := ha
    have ha_lt1 : Valued.v.restrict (a.val - 1) < 1 := ha'.trans_le hγ
    have ha_val1 : Valued.v.restrict a.val = 1 := by
      have h1 : a.val = (a.val - 1) + 1 := by ring
      rw [h1, Valued.v.restrict.map_add_eq_of_lt_right (by simpa using ha_lt1), map_one]
    have hinv_val1 : Valued.v.restrict a⁻¹.val = 1 := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, ha_val1, inv_one]
    have hdiff : a⁻¹.val - 1 = -(a.val - 1) * a⁻¹.val := by
      have h1 : a.val * a⁻¹.val = 1 := a.mul_inv
      calc a⁻¹.val - 1 = a⁻¹.val - a.val * a⁻¹.val := by rw [h1]
        _ = -(a.val - 1) * a⁻¹.val := by ring
    rw [hdiff, map_mul, Valuation.map_neg, hinv_val1, mul_one]
    exact ha'

/-- Continuous local field embedding `v.localField →+* V.valuation.Completion` for any
valuation ring `V` of `AlgebraicClosure F` lying over `v.valSubring`. -/
theorem exists_localEmbed_self {k₀ F : Type} [Field k₀] [Field F] [Algebra k₀ F]
    [Algebra (RatFunc k₀) F] (h : IsGlobalFunctionField k₀ F)
    (v : GlobalFunctionFieldPlace k₀ F) (V : ValuationSubring (AlgebraicClosure F))
    (hV : V.comap (algebraMap F (AlgebraicClosure F)) = v.valSubring) :
    ∃ ι : v.localField →+* V.valuation.Completion,
      Continuous ι ∧
      (∀ x : F, ι (algebraMap F v.localField x) =
        (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) x)) : V.valuation.Completion)) ∧
      (∀ z ∈ v.localIntegers, Valued.v (R := V.valuation.Completion) (ι z) ≤ 1) ∧
      (∀ u : v.localFieldˣ, Valued.v (R := V.valuation.Completion) (ι u.val) = 1 ↔ u ∈ localUnits v) ∧
      (∀ z : v.localField, ι z ∈ closure (Set.range fun t : F =>
        (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) t)) : V.valuation.Completion))) := by
  let pv := placeEquiv h v
  let jW := WithVal.equiv v.valSubring.valuation
  let f : WithVal v.valSubring.valuation →+* V.valuation.Completion :=
    (LB4.inc V).comp ((algebraMap F (AlgebraicClosure F)).comp jW.toRingHom)
  have hf_apply (x : WithVal v.valSubring.valuation) :
      f x = (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) (jW x))) : V.valuation.Completion) := rfl
  have hv_dvr : IsDiscreteValuationRing v.valSubring := LB4Liuxiv.isDiscreteValuationRing v h
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.valSubring
  have hπ0 : (π : F) ≠ 0 := fun e => hπ.ne_zero (Subtype.ext e)
  have hmem_V_of_v : ∀ x : F, x ∈ v.valSubring → algebraMap F (AlgebraicClosure F) x ∈ V :=
    fun x hx => (SetLike.ext_iff.mp hV x).mpr hx
  have hmem_v_of_V : ∀ x : F, algebraMap F (AlgebraicClosure F) x ∈ V → x ∈ v.valSubring :=
    fun x hx => (SetLike.ext_iff.mp hV x).mp hx
  have hπ_lt : V.valuation (algebraMap F (AlgebraicClosure F) π.val) < 1 := by
    have hlt : v.valSubring.valuation π.val < 1 :=
      (v.valSubring.valuation_lt_one_iff π).mp hπ.not_isUnit
    have hinv_not : (π : F)⁻¹ ∉ v.valSubring := by
      intro hm
      have hle := (v.valSubring.valuation_le_one_iff _).mpr hm
      rw [map_inv₀, inv_le_one₀ (by simp [pos_iff_ne_zero, hπ0])] at hle
      exact not_lt_of_ge hle hlt
    have hinv_not' : (algebraMap F (AlgebraicClosure F) π.val)⁻¹ ∉ V := by
      intro hm
      apply hinv_not
      apply hmem_v_of_V
      rwa [map_inv₀]
    exact V.mem_nonunits_iff.mp (V.mem_nonunits_iff_or.mpr (Or.inr hinv_not'))
  have htend : Tendsto (fun m : ℕ =>
      (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) π.val)) : V.valuation.Completion) ^ m)
      atTop (𝓝 0) :=
    TorD.decay (v := pv) (V := V) hV hπ_lt
  have cf : Continuous f := by
    apply continuous_of_continuousAt_zero
    rw [ContinuousAt, map_zero]
    rw [(Valued.hasBasis_nhds_zero _ _).tendsto_right_iff] at htend ⊢
    intro g_val _
    obtain ⟨m, hm⟩ := (htend g_val trivial).exists
    let a : F := π.val ^ m
    have ha0 : a ≠ 0 := pow_ne_zero m hπ0
    have he : ∀ᶠ x : WithVal v.valSubring.valuation in 𝓝 0,
        x / jW.symm a ∈ Valued.v.valuationSubring := by
      have ct : Continuous (fun x : WithVal v.valSubring.valuation => x / jW.symm a) :=
        continuous_id.div_const _
      apply (ct.tendsto 0).eventually
      apply (Valued.isOpen_valuationSubring _).eventually_mem
      simp only [zero_div]
      exact zero_mem _
    filter_upwards [he] with x hx
    have hmem : jW x / a ∈ v.valSubring := by
      have h' : v.valSubring.valuation (jW (x / jW.symm a)) ≤ 1 := hx
      rw [map_div₀, RingEquiv.apply_symm_apply, v.valSubring.valuation_le_one_iff] at h'
      exact h'
    have hmemV : algebraMap F (AlgebraicClosure F) (jW x / a) ∈ V := hmem_V_of_v _ hmem
    have hle1 : Valued.v (R := V.valuation.Completion) (LB4.inc V (algebraMap F (AlgebraicClosure F) (jW x / a))) ≤ 1 := by
      rw [LB4.val_inc, V.valuation_le_one_iff]
      exact hmemV
    have hmul : f x =
        (LB4.inc V (algebraMap F (AlgebraicClosure F) π.val)) ^ m *
          LB4.inc V (algebraMap F (AlgebraicClosure F) (jW x / a)) := by
      rw [hf_apply]
      change LB4.inc V (algebraMap F (AlgebraicClosure F) (jW x)) = _
      rw [← map_pow, ← map_mul, ← map_pow, ← map_mul, mul_div_cancel₀ _ ha0]
    have hle_v : Valued.v (R := V.valuation.Completion) (f x) ≤
        Valued.v (R := V.valuation.Completion) ((LB4.inc V (algebraMap F (AlgebraicClosure F) π.val)) ^ m) := by
      rw [hmul, map_mul]
      exact mul_le_of_le_one_right zero_le hle1
    have hle_r : Valued.v.restrict (f x) ≤
        Valued.v.restrict ((LB4.inc V (algebraMap F (AlgebraicClosure F) π.val)) ^ m) := by
      rw [Valuation.restrict_le_iff]; exact hle_v
    exact lt_of_le_of_lt hle_r hm
  let ι : v.localField →+* V.valuation.Completion := UniformSpace.Completion.extensionHom f cf
  have hι_cont : Continuous ι := UniformSpace.Completion.continuous_extension
  have hι_alg : ∀ x : F, ι (algebraMap F v.localField x) =
      (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) x)) : V.valuation.Completion) :=
    fun x => UniformSpace.Completion.extensionHom_coe f cf (jW.symm x)
  have hι_int : ∀ z ∈ v.localIntegers, Valued.v (R := V.valuation.Completion) (ι z) ≤ 1 := by
    intro z hz
    have hz_cl : z ∈ closure (algebraMap F v.localField '' (v.valSubring : Set F)) := by
      rw [mem_closure_iff]
      intro U hU hzU
      obtain ⟨_, ⟨hxU, hxO⟩, x, rfl⟩ :=
        mem_closure_iff.mp (v.algebraMap_denseRange z) (U ∩ (v.localIntegers : Set v.localField))
          (hU.inter v.localIntegers_open) ⟨hzU, hz⟩
      exact ⟨algebraMap F v.localField x, hxU, x, (v.mem_localIntegers_iff x).mp hxO, rfl⟩
    have hmem_cl : ι z ∈ closure ((Valued.v (R := V.valuation.Completion)).valuationSubring : Set V.valuation.Completion) := by
      refine map_mem_closure hι_cont hz_cl ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [hι_alg x]
      change Valued.v (LB4.inc V (algebraMap F (AlgebraicClosure F) x)) ≤ 1
      rw [LB4.val_inc, V.valuation_le_one_iff]
      exact hmem_V_of_v x hx
    rwa [(Valued.isClosed_valuationSubring V.valuation.Completion).closure_eq] at hmem_cl
  have hι_unit_of : ∀ u : v.localFieldˣ, u ∈ localUnits v →
      Valued.v (R := V.valuation.Completion) (ι u.val) = 1 := by
    intro u hu
    have hle1 : Valued.v (R := V.valuation.Completion) (ι u.val) ≤ 1 := hι_int u.val hu.1
    have hle2 : Valued.v (R := V.valuation.Completion) (ι u⁻¹.val) ≤ 1 := hι_int u⁻¹.val hu.2
    have hu_ne : ι u.val ≠ 0 := (map_ne_zero ι).mpr u.ne_zero
    rw [Units.val_inv_eq_inv_val, map_inv₀, map_inv₀,
      inv_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hu_ne))] at hle2
    exact le_antisymm hle1 hle2
  have hι_unit : ∀ u : v.localFieldˣ,
      Valued.v (R := V.valuation.Completion) (ι u.val) = 1 ↔ u ∈ localUnits v := by
    intro u
    refine ⟨fun h1 => ?_, hι_unit_of u⟩
    by_contra hnot
    have hne0 : ordAt h v u ≠ 0 := fun h0 => hnot ((ordAt_eq_zero_iff h v u).mp h0)
    let π_u : v.localFieldˣ := Units.map (algebraMap F v.localField).toMonoidHom (Units.mk0 π.val hπ0)
    have hπ_ord_pos : 0 < ordAt h v π_u := by
      rw [ordAt_pos_iff]
      change Valued.v (algebraMap F v.localField π.val) < 1
      rw [v.valuation_algebraMap]
      exact (v.valSubring.valuation_lt_one_iff π).mp hπ.not_isUnit
    have hιπ_lt : Valued.v (R := V.valuation.Completion) (ι π_u.val) < 1 := by
      change Valued.v (ι (algebraMap F v.localField π.val)) < 1
      rw [hι_alg π.val]
      change Valued.v (LB4.inc V (algebraMap F (AlgebraicClosure F) π.val)) < 1
      rw [LB4.val_inc]
      exact hπ_lt
    have hcontra (u' : v.localFieldˣ) (hu'1 : Valued.v (R := V.valuation.Completion) (ι u'.val) = 1)
        (hpos : 0 < ordAt h v u') : False := by
      let m : ℕ := (ordAt h v π_u).toNat
      let n : ℕ := (ordAt h v u').toNat
      have hm_eq : (m : ℤ) = ordAt h v π_u := Int.toNat_of_nonneg hπ_ord_pos.le
      have hn_eq : (n : ℤ) = ordAt h v u' := Int.toNat_of_nonneg hpos.le
      have hn_pos : 0 < n := by omega
      let w : v.localFieldˣ := u' ^ m * (π_u ^ n)⁻¹
      have hw_unit : w ∈ localUnits v := by
        rw [← ordAt_eq_zero_iff h v, ordAt_mul, ordAt_inv_eq h v, ← zpow_natCast, ← zpow_natCast,
          ordAt_zpow, ordAt_zpow, hm_eq, hn_eq]
        ring
      have hw1 : Valued.v (R := V.valuation.Completion) (ι w.val) = 1 := hι_unit_of w hw_unit
      have hmul_eq : (u' ^ m).val = w.val * (π_u ^ n).val := by
        rw [← Units.val_mul]
        congr 1
        simp [w]
      have hval_lhs : Valued.v (R := V.valuation.Completion) (ι (u' ^ m).val) = 1 := by
        rw [Units.val_pow_eq_pow_val, map_pow, map_pow, hu'1, one_pow]
      have hval_rhs : Valued.v (R := V.valuation.Completion) (ι (u' ^ m).val) < 1 := by
        rw [hmul_eq, map_mul, map_mul, hw1, one_mul, Units.val_pow_eq_pow_val, map_pow, map_pow]
        exact pow_lt_one₀ zero_le hιπ_lt hn_pos.ne'
      exact hval_rhs.ne hval_lhs
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · apply hcontra u⁻¹
      · rw [Units.val_inv_eq_inv_val, map_inv₀, map_inv₀, h1, inv_one]
      · rw [ordAt_inv_eq h v]; omega
    · exact hcontra u h1 hgt
  refine ⟨ι, hι_cont, hι_alg, hι_int, hι_unit, fun z => ?_⟩
  refine map_mem_closure hι_cont (v.algebraMap_denseRange z) ?_
  rintro _ ⟨x, rfl⟩
  rw [hι_alg x]
  exact Set.mem_range_self x

end PlaceEquivAndLocalEmbed

section ReciprocityFromGalois

set_option maxHeartbeats 600000 in
/-- Global Weil reciprocity for GL1: any finite-image Galois character `η : Aut F →* k_algˣ`
(factoring through a finite Galois `L / F` and unramified on cofinite `U`) yields a locally
constant idele class character `χ : (FunctionFieldAdeleRing k₀ F)ˣ →* ℂˣ`, unramified on `U`,
matching `ι ∘ η` on every Frobenius lift at every `v ∈ U`. -/
theorem reciprocityChar_of_finite_galois
    (p l : ℕ) [hp : Fact p.Prime] [hl : Fact l.Prime] (hp_ne : p ≠ l)
    (F k_alg : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [NormedField k_alg] [NormedAlgebra (Padic l) k_alg] [Algebra.IsAlgebraic (Padic l) k_alg]
    [IsAlgClosed k_alg] (ι : k_alg ≃+* ℂ)
    {k₀ : Type} [Field k₀] [Algebra k₀ F] [Algebra (RatFunc k₀) F]
    (h : IsGlobalFunctionField k₀ F)
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (W : {v : ValuationSubring F // IsDiscreteValuationRing v} → ValuationSubring (AlgebraicClosure F))
    (hW : ∀ v, (W v).comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (U : Set (GlobalFunctionFieldPlace k₀ F)) (hUc : Uᶜ.Finite)
    (η : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* k_algˣ)
    (hfac : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, g ∈ L.fixingSubgroup → η g = 1)
    (hunram : ∀ v ∈ U, ∀ γ ∈ (W (placeEquiv h v)).inertiaSubgroup F, η γ.val = 1) :
    ∃ χ : (FunctionFieldAdeleRing k₀ F)ˣ →* ℂˣ,
      IsLocallyConstant χ ∧
      (∀ x : Fˣ, χ (diagonalUnitsEmbedding h x) = 1) ∧
      (∀ v ∈ U, ∀ u ∈ localUnits v, χ (ideleSingle k₀ F v u) = 1) ∧
      (∀ v ∈ U, ∀ γ : (W (placeEquiv h v)).decompositionSubgroup F,
        (∀ x : W (placeEquiv h v), (W (placeEquiv h v)).valuation
          ((γ⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1) →
        χ (ideleSingle k₀ F v (uniformizerAt h v)) = Units.map ι.toMonoidHom (η γ.val)) := by
  let E := AlgebraicClosure F
  let G := E ≃ₐ[F] E
  let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
  let M := Fin 1 → ℤ
  let Y := M →+ ℤ
  let L0 : IntermediateField F E := ⊥
  have hL0_fd : FiniteDimensional F L0 :=
    Module.Finite.equiv (IntermediateField.botEquiv F E).symm.toLinearEquiv
  have hL0_gal : IsGalois F L0 :=
    IsGalois.of_algEquiv (IntermediateField.botEquiv F E).symm
  let a : G →* (M ≃ₗ[ℤ] M) := 1
  let c : G → Y → k_algˣ := fun g μ => η g ^ (μ (fun _ => 1))
  let ηL : (L ≃ₐ[F] L) →* k_algˣ :=
    { toFun := fun g => η (AlgEquiv.restrictNormalHom_surjective E g).choose
      map_one' := by
        apply hfac
        rw [← L.restrictNormalHom_ker, MonoidHom.mem_ker]
        exact (AlgEquiv.restrictNormalHom_surjective E (1 : L ≃ₐ[F] L)).choose_spec
      map_mul' := fun g₁ g₂ => by
        let s₁ := (AlgEquiv.restrictNormalHom_surjective E g₁).choose
        let s₂ := (AlgEquiv.restrictNormalHom_surjective E g₂).choose
        let s₁₂ := (AlgEquiv.restrictNormalHom_surjective E (g₁ * g₂)).choose
        have hker : s₁₂⁻¹ * (s₁ * s₂) ∈ L.fixingSubgroup := by
          rw [← L.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv, map_mul,
            (AlgEquiv.restrictNormalHom_surjective E g₁).choose_spec,
            (AlgEquiv.restrictNormalHom_surjective E g₂).choose_spec,
            (AlgEquiv.restrictNormalHom_surjective E (g₁ * g₂)).choose_spec, inv_mul_cancel]
        have h1 := hfac _ hker
        rw [map_mul, map_inv, map_mul, inv_mul_eq_one] at h1
        exact h1 }
  have hηL_eq (g : G) : η g = ηL (AlgEquiv.restrictNormalHom L g) := by
    let s := (AlgEquiv.restrictNormalHom_surjective E (AlgEquiv.restrictNormalHom L g)).choose
    have hker : g⁻¹ * s ∈ L.fixingSubgroup := by
      rw [← L.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv,
        (AlgEquiv.restrictNormalHom_surjective E (AlgEquiv.restrictNormalHom L g)).choose_spec,
        inv_mul_cancel]
    have h1 := hfac _ hker
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1
  let S_fin : Finset k_alg := Finset.univ.image (fun g : L ≃ₐ[F] L => (ηL g).val)
  let K_B : IntermediateField (Padic l) k_alg := IntermediateField.adjoin (Padic l) (S_fin : Set k_alg)
  have hKB_fd : FiniteDimensional (Padic l) K_B :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := Padic l) x).isIntegral
  let B : Subalgebra (Padic l) k_alg := K_B.toSubalgebra
  have hB_fd : FiniteDimensional (Padic l) B := hKB_fd
  have hc_mem_B (g : G) (μ : Y) : (c g μ).val ∈ B := by
    change (η g ^ μ (fun _ => 1)).val ∈ K_B
    rw [Units.val_zpow_eq_zpow_val, hηL_eq g]
    have hmem : (ηL (AlgEquiv.restrictNormalHom L g)).val ∈ K_B :=
      IntermediateField.subset_adjoin (Padic l) (S_fin : Set k_alg)
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
    exact zpow_mem hmem _
  have hfix_open : IsOpen (L.fixingSubgroup : Set G) := L.fixingSubgroup_isOpen
  have hc_cont (μ : Y) : Continuous (fun g : G => (c g μ).val) := by
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have hnbhd : (fun x : G => g⁻¹ * x) ⁻¹' (L.fixingSubgroup : Set G) ∈ 𝓝 g :=
      (hfix_open.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
    filter_upwards [hnbhd] with x hx
    have h1 : η (g⁻¹ * x) = 1 := hfac _ hx
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    simp only [c, h1]
  have hUrec_sub : placeEquiv h '' U ⊆
      {pv : P | ∀ γ ∈ (W pv).inertiaSubgroup F, a γ.val = 1 ∧ ∀ μ : Y, c γ.val μ = 1} := by
    rintro _ ⟨v, hvU, rfl⟩ γ hγ
    refine ⟨rfl, fun μ => ?_⟩
    simp only [c, hunram v hvU γ hγ, one_zpow]
  have hUrec_fin : ({pv : P | ∀ γ ∈ (W pv).inertiaSubgroup F, a γ.val = 1 ∧ ∀ μ : Y, c γ.val μ = 1}ᶜ : Set P).Finite := by
    have hsub : {pv : P | ∀ γ ∈ (W pv).inertiaSubgroup F, a γ.val = 1 ∧ ∀ μ : Y, c γ.val μ = 1}ᶜ ⊆
        placeEquiv h '' Uᶜ := by
      intro pv hpv
      refine ⟨(placeEquiv h).symm pv, fun hu => hpv ?_, (placeEquiv h).apply_symm_apply pv⟩
      exact hUrec_sub ⟨(placeEquiv h).symm pv, hu, (placeEquiv h).apply_symm_apply pv⟩
    exact (hUc.image (placeEquiv h)).subset hsub
  obtain ⟨A, hA_mem, H, hH_mem, χ_rec, hχ_open, hχ_frob⟩ :=
    Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity p l 1 F k_alg ι L0 a c B W
      hp_ne (fun _ _ => rfl) hW hB_fd (fun g _ μ => hc_mem_B g μ)
      (fun μ => (hc_cont μ).continuousOn)
      (fun g _ μ ν => by
        change η g ^ (μ (fun _ => 1) + ν (fun _ => 1)) = η g ^ μ (fun _ => 1) * η g ^ ν (fun _ => 1)
        rw [zpow_add])
      (fun g _ h' _ μ => by
        simp only [c, map_mul, mul_zpow]
        rfl)
      hUrec_fin
  -- Index local embeddings directly by `pv : P` (`((placeEquiv h).symm pv).valSubring = pv.val` is defeq!)
  choose ι_loc hι_cont hι_alg hι_int hι_unit hι_base using
    fun pv : P => exists_localEmbed_self h ((placeEquiv h).symm pv) (W pv) (hW pv)
  let Φ_raw (x : (FunctionFieldAdeleRing k₀ F)ˣ) (pv : P) (m : M) : ((W pv).valuation.Completion)ˣ :=
    (Units.map (ι_loc pv).toMonoidHom (ideleGroupEquiv k₀ F x ((placeEquiv h).symm pv))) ^ (m 0)
  have hΦ_raw_val (x : (FunctionFieldAdeleRing k₀ F)ˣ) (pv : P) (m : M) :
      (Φ_raw x pv m).val = (ι_loc pv (ideleGroupEquiv k₀ F x ((placeEquiv h).symm pv)).val) ^ (m 0) := by
    change ((Units.map (ι_loc pv).toMonoidHom (ideleGroupEquiv k₀ F x ((placeEquiv h).symm pv))) ^ (m 0)).val = _
    rw [Units.val_zpow_eq_zpow_val]
    rfl
  have hΦ_mem (x : (FunctionFieldAdeleRing k₀ F)ˣ) : Φ_raw x ∈ A := by
    rw [hA_mem]
    refine ⟨fun pv => ⟨fun m m' => by simp only [Φ_raw, Pi.add_apply, zpow_add], fun γ m => ?_⟩, ?_⟩
    · have hsame : a γ.val m = m := rfl
      rw [hsame]
      have hbase_mem : (Φ_raw x pv m).val ∈ closure (Set.range fun t : F =>
          (↑(WithVal.toVal (W pv).valuation (algebraMap F E t)) : (W pv).valuation.Completion)) := by
        rw [hΦ_raw_val, ← map_zpow₀]
        exact hι_base pv _
      let diag : (W pv).valuation.Completion → (W pv).valuation.Completion × (W pv).valuation.Completion :=
        fun z => (z, z)
      have hdiag_cont : Continuous diag := continuous_id.prodMk continuous_id
      change diag (Φ_raw x pv m).val ∈ _
      refine map_mem_closure hdiag_cont hbase_mem ?_
      rintro _ ⟨t, rfl⟩
      refine ⟨⟨algebraMap F E t, IntermediateField.algebraMap_mem L0 t⟩, ?_⟩
      have hγt : γ.val (algebraMap F E t) = algebraMap F E t := γ.val.commutes t
      simp only [hγt]
      rfl
    · have hfin_u : {v : GlobalFunctionFieldPlace k₀ F | ideleGroupEquiv k₀ F x v ∉ localUnits v}.Finite :=
        Filter.eventually_cofinite.mp (ideleGroupEquiv k₀ F x).2
      refine (hfin_u.image (placeEquiv h)).subset ?_
      intro pv hpv
      refine ⟨(placeEquiv h).symm pv, fun hu => hpv fun m => ?_, (placeEquiv h).apply_symm_apply pv⟩
      have hu1 : Valued.v (R := (W pv).valuation.Completion)
          (ι_loc pv (ideleGroupEquiv k₀ F x ((placeEquiv h).symm pv)).val) = 1 :=
        (hι_unit pv _).mpr hu
      rw [hΦ_raw_val, map_zpow₀, hu1, one_zpow]
  let Φ : (FunctionFieldAdeleRing k₀ F)ˣ →* A :=
    { toFun := fun x => ⟨Φ_raw x, hΦ_mem x⟩
      map_one' := Subtype.ext (by ext pv m; simp [Φ_raw])
      map_mul' := fun x y => Subtype.ext (by
        ext pv m
        change (Φ_raw (x * y) pv m).val = (Φ_raw x pv m * Φ_raw y pv m).val
        rw [Units.val_mul, hΦ_raw_val, hΦ_raw_val, hΦ_raw_val, ← mul_zpow, ← map_mul]
        congr 2) }
  let χ : (FunctionFieldAdeleRing k₀ F)ˣ →* ℂˣ := (χ_rec.comp (QuotientGroup.mk' H)).comp Φ
  -- Step 1: `χ` is locally constant!
  have hχ_lc : IsLocallyConstant χ := by
    obtain ⟨N, hN_open, hN_van⟩ := hχ_open
    have hloc_open (pv : P) :
        ∃ n : ℕ, 0 < n ∧ ∀ u ∈ congSubgroup h ((placeEquiv h).symm pv) n, ∀ m : M,
          ((Units.map (ι_loc pv).toMonoidHom u) ^ (m 0)).val ∈ N pv := by
      let K_pv := (W pv).valuation.Completion
      have hN1 : (fun z : K_pv => z + 1) ⁻¹' N pv ∈ 𝓝 (0 : K_pv) :=
        ((hN_open pv).1.preimage (continuous_id.add continuous_const)).mem_nhds (by simpa using (hN_open pv).2)
      obtain ⟨γ, _, hγ_sub⟩ := (Valued.hasBasis_nhds_zero K_pv _).mem_iff.mp hN1
      let γ' : (Valued.v (R := K_pv)).ValueGroup₀ˣ := if γ.val ≤ 1 then γ else 1
      have hγ'_le1 : γ'.val ≤ 1 := by
        dsimp only [γ']; split_ifs with hle; exact hle; exact le_rfl
      have hγ'_le : γ'.val ≤ γ.val := by
        dsimp only [γ']; split_ifs with hle; exact le_rfl; exact le_of_not_ge hle
      let B1 : Subgroup K_pvˣ := unitBallSubgroup γ' hγ'_le1
      have hB1_open : IsOpen (B1 : Set K_pvˣ) :=
        (isOpen_restrict_lt γ').preimage (Units.continuous_val.sub continuous_const)
      have hpre_open : IsOpen ((Units.map (ι_loc pv).toMonoidHom) ⁻¹' (B1 : Set K_pvˣ)) := by
        have hcont_map : Continuous (Units.map (ι_loc pv).toMonoidHom) :=
          Units.continuous_iff.mpr
            ⟨(hι_cont pv).comp Units.continuous_val, (hι_cont pv).comp Units.continuous_coe_inv⟩
        exact hB1_open.preimage hcont_map
      obtain ⟨n, hn_pos, hn_sub⟩ := exists_congSubgroup_le h ((placeEquiv h).symm pv) hpre_open (by simp)
      refine ⟨n, hn_pos, fun u hu m => ?_⟩
      have hu_B1 : Units.map (ι_loc pv).toMonoidHom u ∈ B1 := hn_sub hu
      have hpow_B1 : (Units.map (ι_loc pv).toMonoidHom u) ^ (m 0) ∈ B1 := B1.zpow_mem hu_B1 (m 0)
      have hlt : Valued.v.restrict (((Units.map (ι_loc pv).toMonoidHom u) ^ (m 0)).val - 1) < γ.val :=
        lt_of_lt_of_le hpow_B1 hγ'_le
      have hmem := hγ_sub hlt
      simpa using hmem
    choose n hn_pos hn_sub using hloc_open
    let S_bad : Finset (GlobalFunctionFieldPlace k₀ F) := hUc.toFinset
    let W_S : Subgroup (∀ v : S_bad, v.val.localFieldˣ) :=
      { carrier := Set.univ.pi fun v => (congSubgroup h v.val (n (placeEquiv h v.val)) : Set v.val.localFieldˣ)
        one_mem' := fun v _ => (congSubgroup h v.val (n (placeEquiv h v.val))).one_mem
        mul_mem' := fun ha hb v hv => (congSubgroup h v.val (n (placeEquiv h v.val))).mul_mem (ha v hv) (hb v hv)
        inv_mem' := fun ha v hv => (congSubgroup h v.val (n (placeEquiv h v.val))).inv_mem (ha v hv) }
    have hWS_open : IsOpen (W_S : Set (∀ v : S_bad, v.val.localFieldˣ)) :=
      isOpen_set_pi Set.finite_univ fun v _ => congSubgroup_open h v.val (n (placeEquiv h v.val))
    have hlev_open : IsOpen (level S_bad W_S : Set (FunctionFieldAdeleRing k₀ F)ˣ) :=
      level_open S_bad W_S hWS_open
    have hlev_sub : level S_bad W_S ≤ χ.ker := by
      intro x hx
      rw [mem_level] at hx
      change χ_rec (QuotientGroup.mk' H (Φ x)) = 1
      apply hN_van (Φ x)
      · intro pv _ m
        let v := (placeEquiv h).symm pv
        have hu : ideleGroupEquiv k₀ F x v ∈ localUnits v := by
          by_cases hvS : v ∈ S_bad
          · exact (hx.1 ⟨v, hvS⟩ (Set.mem_univ _)).1
          · exact hx.2 v hvS
        have hu1 := (hι_unit pv _).mpr hu
        change Valued.v (Φ_raw x pv m).val = 1
        rw [hΦ_raw_val, map_zpow₀, hu1, one_zpow]
      · intro pv hpv m
        let v := (placeEquiv h).symm pv
        have hvU : v ∉ U := fun hvU => hpv (hUrec_sub ⟨v, hvU, (placeEquiv h).apply_symm_apply pv⟩)
        have hvS : v ∈ S_bad := hUc.mem_toFinset.mpr hvU
        have hmem_c : ideleGroupEquiv k₀ F x v ∈ congSubgroup h v (n pv) := by
          have h1 : ideleGroupEquiv k₀ F x v ∈ congSubgroup h v (n (placeEquiv h v)) :=
            hx.1 ⟨v, hvS⟩ (Set.mem_univ _)
          rwa [(placeEquiv h).apply_symm_apply pv] at h1
        exact hn_sub pv _ hmem_c m
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hnbhd : (fun y => x⁻¹ * y) ⁻¹' (level S_bad W_S : Set (FunctionFieldAdeleRing k₀ F)ˣ) ∈ 𝓝 x :=
      (hlev_open.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
    filter_upwards [hnbhd] with y hy
    have h1 : χ (x⁻¹ * y) = 1 := hlev_sub hy
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1.symm
  -- Step 2: `χ` vanishes on principal ideles!
  have hχ_prin : ∀ x : Fˣ, χ (diagonalUnitsEmbedding h x) = 1 := by
    intro x
    change χ_rec (QuotientGroup.mk' H (Φ (diagonalUnitsEmbedding h x))) = 1
    suffices hmemH : Φ (diagonalUnitsEmbedding h x) ∈ H by
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr hmemH, map_one]
    rw [hH_mem]
    let bx : L0ˣ := Units.map (algebraMap F L0).toMonoidHom x
    refine ⟨fun m => bx ^ (m 0), fun m m' => by simp [zpow_add], fun g m => ?_, fun pv m => ?_⟩
    · change g ((bx ^ (m 0)).val.val) = (bx ^ (m 0)).val.val
      rw [Units.val_zpow_eq_zpow_val, show (bx.val ^ (m 0) : L0).val = (bx.val.val) ^ (m 0) from map_zpow₀ L0.val _ _,
        map_zpow₀]
      have hbx : bx.val.val = algebraMap F E x.val := rfl
      rw [hbx, g.commutes]
    · change (Φ_raw (diagonalUnitsEmbedding h x) pv m).val = _
      rw [hΦ_raw_val]
      have hdiag : (ideleGroupEquiv k₀ F (diagonalUnitsEmbedding h x) ((placeEquiv h).symm pv)).val =
          algebraMap F ((placeEquiv h).symm pv).localField x.val := rfl
      rw [hdiag, hι_alg pv x.val]
      have hbx : (bx ^ (m 0)).val.val = (algebraMap F E x.val) ^ (m 0) := by
        rw [Units.val_zpow_eq_zpow_val, show (bx.val ^ (m 0) : L0).val = (bx.val.val) ^ (m 0) from map_zpow₀ L0.val _ _]; rfl
      rw [hbx]
      change (LB4.inc (W pv) (algebraMap F E x.val)) ^ (m 0) =
        LB4.inc (W pv) ((algebraMap F E x.val) ^ (m 0))
      rw [map_zpow₀]
  -- Step 3: `χ` is unramified on `U`!
  have hχ_unram : ∀ v ∈ U, ∀ u ∈ localUnits v, χ (ideleSingle k₀ F v u) = 1 := by
    intro v hvU u hu
    obtain ⟨N, hN_open, hN_van⟩ := hχ_open
    change χ_rec (QuotientGroup.mk' H (Φ (ideleSingle k₀ F v u))) = 1
    apply hN_van (Φ (ideleSingle k₀ F v u))
    · intro pv _ m
      change Valued.v (Φ_raw (ideleSingle k₀ F v u) pv m).val = 1
      rw [hΦ_raw_val]
      by_cases hvw : (placeEquiv h).symm pv = v
      · have hval : ideleGroupEquiv k₀ F (ideleSingle k₀ F v u) ((placeEquiv h).symm pv) ∈
            localUnits ((placeEquiv h).symm pv) := by
          cases hvw; rwa [ideleSingle_apply_self]
        rw [map_zpow₀, (hι_unit pv _).mpr hval, one_zpow]
      · rw [ideleSingle_apply_ne hvw, Units.val_one, map_one, one_zpow, map_one]
    · intro pv hpv m
      have hvw : (placeEquiv h).symm pv ≠ v := fun heq =>
        hpv (hUrec_sub ⟨v, hvU, heq ▸ (placeEquiv h).apply_symm_apply pv⟩)
      change (Φ_raw (ideleSingle k₀ F v u) pv m).val ∈ N pv
      rw [hΦ_raw_val, ideleSingle_apply_ne hvw, Units.val_one, map_one, one_zpow]
      exact (hN_open pv).2
  -- Step 4: Match `η` on Frobenius lifts at every `v ∈ U`!
  refine ⟨χ, hχ_lc, hχ_prin, hχ_unram, fun v hvU γ hγ => ?_⟩
  let pv := placeEquiv h v
  have hpv_Urec := hUrec_sub ⟨v, hvU, rfl⟩
  obtain ⟨_, _, hγ_match⟩ := hχ_frob pv hpv_Urec
  have hv_dvr : IsDiscreteValuationRing v.valSubring := LB4Liuxiv.isDiscreteValuationRing v h
  obtain ⟨π, hπ_irr⟩ := IsDiscreteValuationRing.exists_irreducible v.valSubring
  have hπ0 : π.val ≠ 0 := fun e => hπ_irr.ne_zero (Subtype.ext e)
  let π_u : v.localFieldˣ := Units.map (algebraMap F v.localField).toMonoidHom (Units.mk0 π.val hπ0)
  have hπ_ord1 : ordAt h v π_u = 1 := by
    have hπ_pos : 0 < ordAt h v π_u := by
      rw [ordAt_pos_iff]; change Valued.v (algebraMap F v.localField π.val) < 1
      rw [v.valuation_algebraMap]
      exact (v.valSubring.valuation_lt_one_iff π).mp hπ_irr.not_isUnit
    have hπ_le1 : ordAt h v π_u ≤ 1 := by
      have hval_le : Valued.v (uniformizerAt h v).val ≤ Valued.v π_u.val := by
        obtain ⟨y, hy⟩ : ∃ y : F, Valued.v (algebraMap F v.localField y - (uniformizerAt h v).val) <
            Valued.v (uniformizerAt h v).val := by
          have hpos : 0 < Valued.v.restrict (uniformizerAt h v).val :=
            zero_lt_iff.mpr (by simp [(uniformizerAt h v).ne_zero])
          let γ0 : (Valued.v (R := v.localField)).ValueGroup₀ˣ :=
            Units.mk0 (Valued.v.restrict (uniformizerAt h v).val) hpos.ne'
          have hopen : IsOpen {z : v.localField | Valued.v.restrict (z - (uniformizerAt h v).val) < γ0.val} :=
            (isOpen_restrict_lt γ0).preimage (continuous_id.sub continuous_const)
          obtain ⟨_, hmem, y, rfl⟩ := mem_closure_iff.mp (v.algebraMap_denseRange (uniformizerAt h v).val)
            _ hopen (by
              change Valued.v.restrict ((uniformizerAt h v).val - (uniformizerAt h v).val) < γ0.val
              rw [sub_self, map_zero]
              exact zero_lt_iff.mpr γ0.ne_zero)
          exact ⟨y, (Valuation.restrict_lt_iff (v := Valued.v)).mp hmem⟩
        have hy_eq : Valued.v (algebraMap F v.localField y) = Valued.v (uniformizerAt h v).val := by
          have h1 : algebraMap F v.localField y =
              (algebraMap F v.localField y - (uniformizerAt h v).val) + (uniformizerAt h v).val := by ring
          rw [h1, Valued.v.map_add_eq_of_lt_right hy]
        have hy_lt : v.valSubring.valuation y < 1 := by
          rw [← v.valuation_algebraMap, hy_eq]; exact val_uniformizerAt_lt_one h v
        have hy_mem : y ∈ v.valSubring := (v.valSubring.valuation_le_one_iff y).mp hy_lt.le
        have hy_max : (⟨y, hy_mem⟩ : v.valSubring) ∈ IsLocalRing.maximalIdeal v.valSubring :=
          (v.valSubring.valuation_lt_one_iff ⟨y, hy_mem⟩).mpr hy_lt
        rw [hπ_irr.maximalIdeal_eq, Ideal.mem_span_singleton] at hy_max
        obtain ⟨c, hc⟩ := hy_max
        have hyc : y = π.val * c.val := congrArg Subtype.val hc
        rw [← hy_eq, v.valuation_algebraMap, hyc, map_mul]
        change v.valSubring.valuation π.val * v.valSubring.valuation c.val ≤
          Valued.v (algebraMap F v.localField π.val)
        rw [v.valuation_algebraMap]
        exact mul_le_of_le_one_right zero_le ((v.valSubring.valuation_le_one_iff c.val).mpr c.property)
      rw [val_eq_zpow_ordAt h v π_u] at hval_le
      conv_lhs at hval_le => rw [← zpow_one (Valued.v (uniformizerAt h v).val)]
      exact (zpow_right_strictAnti₀ (zero_lt_iff.mpr (val_uniformizerAt_ne_zero h v))
        (val_uniformizerAt_lt_one h v)).le_iff_ge.mp hval_le
    omega
  have hunit_ratio : uniformizerAt h v * π_u⁻¹ ∈ localUnits v := by
    rw [← ordAt_eq_zero_iff h v, ordAt_mul, ordAt_inv_eq h v, ordAt_uniformizerAt, hπ_ord1, add_neg_cancel]
  have hχ_eq_π : χ (ideleSingle k₀ F v (uniformizerAt h v)) = χ (ideleSingle k₀ F v π_u) := by
    have hsplit : uniformizerAt h v = (uniformizerAt h v * π_u⁻¹) * π_u := by
      rw [mul_assoc, inv_mul_cancel, mul_one]
    conv_lhs => rw [hsplit, map_mul, map_mul, hχ_unram v hvU _ hunit_ratio, one_mul]
  let t_π : (W pv).valuation.Completion := LB4.inc (W pv) (algebraMap F E π.val)
  have htπ_unif : t_π ∈ closure (Set.range fun t : F => (↑(WithVal.toVal (W pv).valuation (algebraMap F E t)) : (W pv).valuation.Completion)) ∧
      t_π ≠ 0 ∧ ∀ y ∈ closure (Set.range fun t : F => (↑(WithVal.toVal (W pv).valuation (algebraMap F E t)) : (W pv).valuation.Completion)),
        Valued.v (R := (W pv).valuation.Completion) y < 1 ↔
          ∃ b ∈ closure (Set.range fun t : F => (↑(WithVal.toVal (W pv).valuation (algebraMap F E t)) : (W pv).valuation.Completion)),
            Valued.v (R := (W pv).valuation.Completion) b ≤ 1 ∧ y = t_π * b := by
    have ht_mem : t_π ∈ LB4.base (W pv) := subset_closure (Set.mem_range_self π.val)
    have ht_ne : t_π ≠ 0 := (map_ne_zero (LB4.incl (W pv))).mpr hπ0
    have ht_lt : Valued.v (R := (W pv).valuation.Completion) t_π < 1 :=
      (LB4.lt_incl (hW pv) π.val).mpr ((v.valSubring.valuation_lt_one_iff π).mp hπ_irr.not_isUnit)
    refine ⟨ht_mem, ht_ne, fun y hy => ⟨fun hlt => ?_, fun ⟨b, _, hb, hyeq⟩ => by
      rw [hyeq, map_mul]; exact (mul_le_of_le_one_right zero_le hb).trans_lt ht_lt⟩⟩
    obtain ⟨x, hx⟩ := LB4.val_representative (LB4.incl (W pv)) y hy
    have hs := (LB4.lt_incl (hW pv) x).mp (hx.trans_lt hlt)
    let b : v.valSubring := ⟨x, (v.valSubring.valuation_le_one_iff _).mp hs.le⟩
    have hb : b ∈ IsLocalRing.maximalIdeal v.valSubring := (v.valSubring.valuation_lt_one_iff b).mpr hs
    rw [hπ_irr.maximalIdeal_eq, Ideal.mem_span_singleton] at hb
    obtain ⟨c, hc⟩ := hb
    have hy' : Valued.v y = Valued.v t_π * Valued.v (LB4.incl (W pv) c.val) := by
      rw [← hx, show x = π.val * c.val from congrArg Subtype.val hc, map_mul, map_mul]
      rfl
    refine ⟨y / t_π, (LB4.base (W pv)).div_mem hy ht_mem, ?_, (mul_div_cancel₀ _ ht_ne).symm⟩
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr ht_ne)), one_mul, hy']
    exact mul_le_of_le_one_right zero_le ((LB4.le_incl (hW pv) _).mpr c.property)
  let μ1 : Y :=
    { toFun := fun m => m 0
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hsingle : (∀ w, w ≠ pv → (Φ (ideleSingle k₀ F v π_u)).val w = 1) ∧
      ∀ m : M, ((Φ (ideleSingle k₀ F v π_u)).val pv m).val = t_π ^ (μ1 m) := by
    refine ⟨fun w hwpv => ?_, fun m => ?_⟩
    · ext m
      have hne : (placeEquiv h).symm w ≠ v := fun heq => hwpv (heq ▸ (placeEquiv h).apply_symm_apply w).symm
      change (Φ_raw (ideleSingle k₀ F v π_u) w m).val = 1
      rw [hΦ_raw_val, ideleSingle_apply_ne hne, Units.val_one, map_one, one_zpow]
    · change (Φ_raw (ideleSingle k₀ F v π_u) pv m).val = t_π ^ (m 0)
      rw [hΦ_raw_val]
      have hself : ideleGroupEquiv k₀ F (ideleSingle k₀ F v π_u) ((placeEquiv h).symm pv) =
          Units.map (algebraMap F ((placeEquiv h).symm pv).localField).toMonoidHom (Units.mk0 π.val hπ0) := by
        have hv_eq : (placeEquiv h).symm pv = v := (placeEquiv h).symm_apply_apply v
        cases hv_eq
        exact ideleSingle_apply_self v π_u
      rw [hself]
      change (ι_loc pv (algebraMap F ((placeEquiv h).symm pv).localField π.val)) ^ (m 0) = t_π ^ (m 0)
      rw [hι_alg pv π.val]
      rfl
  have hmatch := ((hγ_match γ hγ).2 μ1 (fun _ _ => rfl) t_π htπ_unif).2 (Φ (ideleSingle k₀ F v π_u)) hsingle
  rw [hχ_eq_π]
  apply Units.ext
  change (χ_rec (QuotientGroup.mk' H (Φ (ideleSingle k₀ F v π_u)))).val = ι (η γ.val).val
  rw [hmatch]
  change ι (η γ.val ^ (1 : ℤ)).val = ι (η γ.val).val
  rw [zpow_one]

end ReciprocityFromGalois

section GaloisPlaceTransitive

/-- Pull back a place `w` of `E` along an `F`-automorphism `γ : E ≃ₐ[F] E`. -/
def placePullback {k_E F E : Type*} [Field k_E] [Field F] [Field E] [Algebra k_E E]
    [Algebra (RatFunc k_E) E] [Algebra F E] (hE : IsGlobalFunctionField k_E E)
    (γ : E ≃ₐ[F] E) (w : GlobalFunctionFieldPlace k_E E) : GlobalFunctionFieldPlace k_E E where
  valSubring := w.valSubring.comap γ.toRingHom
  ne_top := by
    intro htop
    apply w.ne_top
    ext x
    simp only [ValuationSubring.mem_top, iff_true]
    have hmem : γ.symm x ∈ w.valSubring.comap γ.toRingHom :=
      (SetLike.ext_iff.mp htop (γ.symm x)).mpr trivial
    change γ (γ.symm x) ∈ w.valSubring at hmem
    rwa [γ.apply_symm_apply] at hmem
  isTrivialOn := by
    have : Finite k_E := hE.1
    infer_instance

theorem placePullback_comap {k_E F E : Type*} [Field k_E] [Field F] [Field E] [Algebra k_E E]
    [Algebra (RatFunc k_E) E] [Algebra F E] (hE : IsGlobalFunctionField k_E E)
    (γ : E ≃ₐ[F] E) (w : GlobalFunctionFieldPlace k_E E) :
    (placePullback hE γ w).valSubring.comap (algebraMap F E) =
      w.valSubring.comap (algebraMap F E) := by
  ext x
  change γ (algebraMap F E x) ∈ w.valSubring ↔ algebraMap F E x ∈ w.valSubring
  rw [γ.commutes]

theorem placePullback_mul {k_E F E : Type*} [Field k_E] [Field F] [Field E] [Algebra k_E E]
    [Algebra (RatFunc k_E) E] [Algebra F E] (hE : IsGlobalFunctionField k_E E)
    (γ₁ γ₂ : E ≃ₐ[F] E) (w : GlobalFunctionFieldPlace k_E E) :
    placePullback hE (γ₁ * γ₂) w = placePullback hE γ₂ (placePullback hE γ₁ w) := by
  apply GlobalFunctionFieldPlace.ext_valSubring
  ext x; rfl

theorem placePullback_one {k_E F E : Type*} [Field k_E] [Field F] [Field E] [Algebra k_E E]
    [Algebra (RatFunc k_E) E] [Algebra F E] (hE : IsGlobalFunctionField k_E E)
    (w : GlobalFunctionFieldPlace k_E E) :
    placePullback hE (1 : E ≃ₐ[F] E) w = w := by
  apply GlobalFunctionFieldPlace.ext_valSubring
  ext x; rfl

theorem placePullback_placeAbove {k_E F : Type} [Field k_E] [Field F]
    {E : IntermediateField F (AlgebraicClosure F)} [Algebra k_E E] [Algebra (RatFunc k_E) E]
    (hE : IsGlobalFunctionField k_E E)
    (v : {V : ValuationSubring F // IsDiscreteValuationRing V})
    (V : ValuationSubring (AlgebraicClosure F))
    (hV : V.comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (γ : E ≃ₐ[F] E) :
    placePullback hE γ (placeAbove hE v V hV 1) = placeAbove hE v V hV γ := by
  apply GlobalFunctionFieldPlace.ext_valSubring
  ext x; rfl

/-- Galois transitivity on places: for any finite Galois extension `E / F` of global
function fields, every place `w` of `E` lying over `v` equals `placeAbove hE pv V hV γ`
for some `γ : E ≃ₐ[F] E`. -/
theorem galois_place_transitive {k_E F : Type} [Field k_E] [Field F]
    {E : IntermediateField F (AlgebraicClosure F)} [FiniteDimensional F E] [IsGalois F E]
    [Algebra k_E E] [Algebra (RatFunc k_E) E] (hE : IsGlobalFunctionField k_E E)
    (v : {V : ValuationSubring F // IsDiscreteValuationRing V})
    (V : ValuationSubring (AlgebraicClosure F))
    (hV : V.comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (w : GlobalFunctionFieldPlace k_E E)
    (hw : w.valSubring.comap (algebraMap F E) = v.val) :
    ∃ γ : E ≃ₐ[F] E, w = placeAbove hE v V hV γ := by
  by_contra hnot
  push Not at hnot
  let w₀ := placeAbove hE v V hV 1
  let O₀ : Finset (GlobalFunctionFieldPlace k_E E) := Finset.univ.image (fun γ : E ≃ₐ[F] E => placePullback hE γ w₀)
  let O₁ : Finset (GlobalFunctionFieldPlace k_E E) := Finset.univ.image (fun γ : E ≃ₐ[F] E => placePullback hE γ w)
  have hdisj : Disjoint O₀ O₁ := by
    rw [Finset.disjoint_left]
    intro u hu0 hu1
    obtain ⟨γ₀, _, rfl⟩ := Finset.mem_image.mp hu0
    obtain ⟨γ₁, _, heq⟩ := Finset.mem_image.mp hu1
    have hw_eq : w = placePullback hE (γ₀ * γ₁⁻¹) w₀ := by
      have h1 := congrArg (placePullback hE γ₁⁻¹) heq
      rw [← placePullback_mul, mul_inv_cancel, placePullback_one, ← placePullback_mul] at h1
      exact h1
    rw [placePullback_placeAbove] at hw_eq
    exact hnot (γ₀ * γ₁⁻¹) hw_eq
  let T : Finset (GlobalFunctionFieldPlace k_E E) := O₀ ∪ O₁
  have hw_in_O₁ : w ∈ O₁ := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, placePullback_one hE w⟩
  let target : ∀ u : T, u.val.localFieldˣ := fun u =>
    if u.val = w then uniformizerAt hE u.val else 1
  let W_open : Set (∀ u : T, u.val.localFieldˣ) :=
    Set.univ.pi fun u =>
      if u.val = w then
        {y : u.val.localFieldˣ | Valued.v y.val < 1}
      else
        (localUnits u.val : Set u.val.localFieldˣ)
  have hW_open : IsOpen W_open := by
    refine isOpen_set_pi Set.finite_univ fun u _ => ?_
    split_ifs
    · have hopen_lt : IsOpen {z : u.val.localField | Valued.v z < 1} := by
        have h1 : {z : u.val.localField | Valued.v z < 1} =
            {z : u.val.localField | Valued.v.restrict z < (1 : (Valued.v (R := u.val.localField)).ValueGroup₀ˣ).val} := by
          ext z
          change Valued.v z < 1 ↔ Valued.v.restrict z < 1
          exact (Valuation.restrict_lt_one_iff (v := Valued.v)).symm
        rw [h1]
        exact isOpen_restrict_lt (1 : (Valued.v (R := u.val.localField)).ValueGroup₀ˣ)
      exact hopen_lt.preimage Units.continuous_val
    · exact congSubgroup_open hE u.val 0 |> fun ho => by
        have heq : (congSubgroup hE u.val 0 : Set u.val.localFieldˣ) = (localUnits u.val : Set u.val.localFieldˣ) := by
          ext y; simp [congSubgroup]
        rwa [← heq]
  have htarget_mem : target ∈ W_open := by
    intro u _
    dsimp only [target, W_open]
    split_ifs
    · exact val_uniformizerAt_lt_one hE u.val
    · exact (localUnits u.val).one_mem
  have hdense := dense_diagonalUnits (fun u : T => u.val) hE Subtype.val_injective
  obtain ⟨_, hmemW, z, rfl⟩ := (mem_closure_iff.mp (hdense target)) W_open hW_open htarget_mem
  let x : F := Algebra.norm F z.val
  have hnorm_eq : algebraMap F E x = ∏ γ : E ≃ₐ[F] E, γ z.val :=
    Algebra.norm_eq_prod_automorphisms F z.val
  have hval_at (u : GlobalFunctionFieldPlace k_E E) (huT : u ∈ T) (hune : u ≠ w) :
      u.valSubring.valuation z.val = 1 := by
    have h1 : Units.map (algebraMap E u.localField).toMonoidHom z ∈
        (if u = w then {y : u.localFieldˣ | Valued.v y.val < 1} else (localUnits u : Set u.localFieldˣ)) :=
      hmemW ⟨u, huT⟩ (Set.mem_univ _)
    rw [ite_eq_right_iff.mpr fun h => (hune h).elim] at h1
    have h2 : Valued.v (algebraMap E u.localField z.val) = 1 :=
      (mem_localUnits_iff_val hE u (Units.map (algebraMap E u.localField).toMonoidHom z)).mp h1
    rwa [u.valuation_algebraMap] at h2
  have hval_w : w.valSubring.valuation z.val < 1 := by
    have hwT : w ∈ T := Finset.mem_union_right _ hw_in_O₁
    have h1 : Units.map (algebraMap E w.localField).toMonoidHom z ∈
        (if w = w then {y : w.localFieldˣ | Valued.v y.val < 1} else (localUnits w : Set w.localFieldˣ)) :=
      hmemW ⟨w, hwT⟩ (Set.mem_univ _)
    rw [ite_eq_left rfl] at h1
    change Valued.v (algebraMap E w.localField z.val) < 1 at h1
    rwa [w.valuation_algebraMap] at h1
  have hx_mem_v : x ∈ v.val ∧ x⁻¹ ∈ v.val := by
    have hw0_comap : w₀.valSubring.comap (algebraMap F E) = v.val := placeAbove_comap hE v V hV 1
    have hw0_unit (γ : E ≃ₐ[F] E) : γ z.val ∈ w₀.valSubring ∧ (γ z.val)⁻¹ ∈ w₀.valSubring := by
      let u := placePullback hE γ w₀
      have huO0 : u ∈ O₀ := Finset.mem_image.mpr ⟨γ, Finset.mem_univ _, rfl⟩
      have hune : u ≠ w := fun heq => Finset.disjoint_left.mp hdisj huO0 (heq ▸ hw_in_O₁)
      have hv1 := hval_at u (Finset.mem_union_left _ huO0) hune
      have hz_mem : z.val ∈ u.valSubring := (u.valSubring.valuation_le_one_iff _).mp hv1.le
      have hz_inv : z.val⁻¹ ∈ u.valSubring := by
        rw [← u.valSubring.valuation_le_one_iff, map_inv₀, hv1, inv_one]
      exact ⟨hz_mem, by simpa [u, placePullback, map_inv₀] using hz_inv⟩
    have hprod_mem : algebraMap F E x ∈ w₀.valSubring := by
      rw [hnorm_eq]; exact prod_mem fun γ _ => (hw0_unit γ).1
    have hprod_inv : (algebraMap F E x)⁻¹ ∈ w₀.valSubring := by
      rw [hnorm_eq, ← Finset.prod_inv_distrib]; exact prod_mem fun γ _ => (hw0_unit γ).2
    rw [← hw0_comap]
    exact ⟨hprod_mem, by change algebraMap F E x⁻¹ ∈ w₀.valSubring; rwa [map_inv₀]⟩
  have hx_lt_w : w.valSubring.valuation (algebraMap F E x) < 1 := by
    rw [hnorm_eq, map_prod]
    have hle_all (γ : E ≃ₐ[F] E) : w.valSubring.valuation (γ z.val) ≤ 1 := by
      let u := placePullback hE γ w
      have huO1 : u ∈ O₁ := Finset.mem_image.mpr ⟨γ, Finset.mem_univ _, rfl⟩
      have hz_mem : z.val ∈ u.valSubring := by
        by_cases heq : u = w
        · rw [heq, ← w.valSubring.valuation_le_one_iff]; exact hval_w.le
        · rw [← u.valSubring.valuation_le_one_iff]
          exact (hval_at u (Finset.mem_union_right _ huO1) heq).le
      exact (w.valSubring.valuation_le_one_iff _).mpr hz_mem
    have hsplit : ∏ γ : E ≃ₐ[F] E, w.valSubring.valuation (γ z.val) =
        w.valSubring.valuation z.val *
          ∏ γ ∈ (Finset.univ : Finset (E ≃ₐ[F] E)).erase 1, w.valSubring.valuation (γ z.val) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (1 : E ≃ₐ[F] E))]; rfl
    rw [hsplit]
    have hrest_le : ∏ γ ∈ (Finset.univ : Finset (E ≃ₐ[F] E)).erase 1,
        w.valSubring.valuation (γ z.val) ≤ 1 :=
      Finset.prod_le_one fun γ _ => hle_all γ
    exact (mul_le_of_le_one_right zero_le hrest_le).trans_lt hval_w
  have hx_inv_w : (algebraMap F E x)⁻¹ ∈ w.valSubring := by
    have h1 : x⁻¹ ∈ w.valSubring.comap (algebraMap F E) := by rw [hw]; exact hx_mem_v.2
    change algebraMap F E x⁻¹ ∈ w.valSubring at h1
    rwa [map_inv₀] at h1
  have hx_ne : algebraMap F E x ≠ 0 := by
    rw [hnorm_eq]
    exact Finset.prod_ne_zero_iff.mpr fun γ _ => (map_ne_zero γ).mpr z.ne_zero
  have hle_inv : (w.valSubring.valuation (algebraMap F E x))⁻¹ ≤ 1 := by
    rw [← map_inv₀]
    exact (w.valSubring.valuation_le_one_iff _).mpr hx_inv_w
  rw [inv_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hx_ne))] at hle_inv
  exact not_lt_of_ge hle_inv hx_lt_w

end GaloisPlaceTransitive

end
end GL1NormAndReciprocity
