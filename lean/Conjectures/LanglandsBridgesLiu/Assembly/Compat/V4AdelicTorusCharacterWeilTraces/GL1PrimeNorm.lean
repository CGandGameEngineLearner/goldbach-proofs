-- Adapted from community proof Conjectures.LanglandsBridges.V4AdelicTorusCharacterWeilTraces.GL1PrimeNorm.
-- Source revision 320bd10fe89b69df796163865f1c9823acce835a, original SHA256 28a7c86430ceafb07a3dabc7238f7aaf0584308641a6c42abdd9070cf6bbeddc.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridges.V4TorusAdelicMatrixDescent
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4WeilTraceDegreeUntwisting.GlobalNormCenterBase
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1LocalFiltration
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1ReciprocityBridge
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1NormAndReciprocity
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1PrimeLocal

/-!
Prime-degree Galois idele norm and reciprocity norm-vanishing:
1. `prime_galois_ideleNorm`: constructs the continuous idele norm homomorphism
   `Nm : (FunctionFieldAdeleRing k_E E)ˣ →* (FunctionFieldAdeleRing k_F F)ˣ` for any
   prime-degree Galois extension `E / F` via `Nm(a)_v = ι_v⁻¹ (∏ γ, ι_γ (a_{w_γ}))`,
   with global norm compatibility, unramified uniformizer degree formula, and
   split/nonsplit local norm compatibility.
2. `reciprocityChar_comp_norm_eq_one`: if `η` factors through a prime-degree Galois
   extension `E / F` and `χ` is its reciprocity character, then `χ (Nm a) = 1`.
-/

namespace GL1PrimeNorm
noncomputable section

open Filter Topology
open LB4Liuxiv
open LB4Liuxiv.FunctionFieldWeakApproximation
open LB4Liuxiv.FunctionFieldIdeleTopology
open LB4Liuxiv.FunctionFieldIdeleDivisor
open GL1LocalFiltration
open GL1ReciprocityBridge
open GL1NormAndReciprocity
open GL1PrimeLocal
open V4WTDU.GlobalNormCenter

section PrimeGaloisGlobalNorm

/-- Helper to transport `ideleGroupEquiv` evaluation across an equality of global places. -/
theorem cast_idele_eval {k_E E : Type} [Field k_E] [Field E] [Algebra k_E E]
    [Algebra (RatFunc k_E) E]
    {w₁ w₂ : GlobalFunctionFieldPlace k_E E} (heq : w₁ = w₂)
    (a : (FunctionFieldAdeleRing k_E E)ˣ) :
    (ideleGroupEquiv k_E E a w₁).val =
      cast (congrArg (fun u : GlobalFunctionFieldPlace k_E E => u.localField) heq.symm)
        (ideleGroupEquiv k_E E a w₂).val := by
  subst heq; rfl

/-- Helper to transport `cast` of nonzero unit across an equality of global places. -/
theorem cast_localField_ne_zero {k_E E : Type} [Field k_E] [Field E] [Algebra k_E E]
    [Algebra (RatFunc k_E) E]
    {w₁ w₂ : GlobalFunctionFieldPlace k_E E} (heq : w₁ = w₂)
    (y : w₂.localFieldˣ) :
    cast (congrArg (fun u : GlobalFunctionFieldPlace k_E E => u.localField) heq.symm) y.val ≠ 0 := by
  subst heq; exact y.ne_zero

/-- Helper to transport `ideleSingle` evaluation at the same place across an equality. -/
theorem ideleSingle_eval_cast {k_E E : Type} [Field k_E] [Field E] [Algebra k_E E]
    [Algebra (RatFunc k_E) E]
    {w₁ w₂ : GlobalFunctionFieldPlace k_E E} (heq : w₁ = w₂)
    (y : w₂.localFieldˣ) :
    (ideleGroupEquiv k_E E (ideleSingle k_E E w₂ y) w₁).val =
      cast (congrArg (fun u : GlobalFunctionFieldPlace k_E E => u.localField) heq.symm) y.val := by
  subst heq; rw [ideleSingle_apply_self]; rfl

set_option maxHeartbeats 1600000 in
/-- Prime-degree Galois idele norm homomorphism
`Nm : (FunctionFieldAdeleRing k_E E)ˣ →* (FunctionFieldAdeleRing k_F F)ˣ`
via `Nm(a)_v = ι_v⁻¹ (∏ γ : Gal(E/F), ι_γ (a_{w_γ}))`, with continuity, global norm
compatibility, unramified uniformizer degree formula, and local norm compatibility. -/
theorem prime_galois_ideleNorm (p q : ℕ) [hp : Fact p.Prime] (hq : Nat.Prime q)
    {F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    {k_F : Type} [Field k_F] [Algebra k_F F] [Algebra (RatFunc k_F) F]
    (hF : IsGlobalFunctionField k_F F)
    (E : IntermediateField F (BF F)) [FiniteDimensional F E] [IsGalois F E]
    (hdeg : Nat.card (E ≃ₐ[F] E) = q)
    {k_E : Type} [Field k_E] [Algebra k_E E] [Algebra (RatFunc k_E) E]
    (hE : IsGlobalFunctionField k_E E)
    (W : PlaceF F → ValuationSubring (BF F))
    (hW : ∀ v, (W v).comap (algebraMap F (BF F)) = v.val) :
    ∃ Nm : (FunctionFieldAdeleRing k_E E)ˣ →* (FunctionFieldAdeleRing k_F F)ˣ,
      Continuous Nm ∧
      (∀ z : Eˣ, ∃ hz : Algebra.norm F z.val ≠ 0,
        Nm (diagonalUnitsEmbedding hE z) = diagonalUnitsEmbedding hF (Units.mk0 (Algebra.norm F z.val) hz)) ∧
      (∀ (v : GlobalFunctionFieldPlace k_F F) (w : GlobalFunctionFieldPlace k_E E),
        w.valSubring.comap (algebraMap F E) = v.valSubring →
        ∀ u ∈ localUnits w, ∃ u' ∈ localUnits v,
          Nm (ideleSingle k_E E w u) = ideleSingle k_F F v u') ∧
      (∀ (v : GlobalFunctionFieldPlace k_F F) (w : GlobalFunctionFieldPlace k_E E),
        w.valSubring.comap (algebraMap F E) = v.valSubring →
        (∀ s ∈ (W (placeEquiv hF v)).inertiaSubgroup F, s.val ∈ E.fixingSubgroup) →
        ∃ u' ∈ localUnits v,
          Nm (ideleSingle k_E E w (uniformizerAt hE w)) =
            ideleSingle k_F F v ((uniformizerAt hF v) ^ (Nat.card (TorD.dGal E (W (placeEquiv hF v)))) * u')) ∧
      (∀ v : GlobalFunctionFieldPlace k_F F,
        (TorD.dGal E (W (placeEquiv hF v)) = ⊥ →
          ∀ u : v.localFieldˣ, ∃ y : (placeAbove hE (placeEquiv hF v) (W (placeEquiv hF v)) (hW _) 1).localFieldˣ,
            Nm (ideleSingle k_E E (placeAbove hE (placeEquiv hF v) (W (placeEquiv hF v)) (hW _) 1) y) =
              ideleSingle k_F F v u) ∧
        (TorD.dGal E (W (placeEquiv hF v)) = ⊤ →
          let w₀ := placeAbove hE (placeEquiv hF v) (W (placeEquiv hF v)) (hW _) 1
          ∃ (alg : Algebra v.localField w₀.localField),
            (∀ x : F, @algebraMap v.localField w₀.localField _ _ alg (algebraMap F v.localField x) =
              algebraMap E w₀.localField (algebraMap F E x)) ∧
            @FiniteDimensional v.localField w₀.localField _ _ alg.toModule ∧
            @Module.finrank v.localField w₀.localField _ _ alg.toModule = q ∧
            ∀ y : w₀.localFieldˣ, ∃ hy : @Algebra.norm v.localField w₀.localField _ _ alg y.val ≠ 0,
              Nm (ideleSingle k_E E w₀ y) =
                ideleSingle k_F F v (Units.mk0 (@Algebra.norm v.localField w₀.localField _ _ alg y.val) hy))) := by
  classical
  have : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  choose ι_v hιv_cont hιv_alg hιv_int hιv_unit _ using fun v : GlobalFunctionFieldPlace k_F F =>
    exists_localEmbed_self hF v (W (placeEquiv hF v)) (hW (placeEquiv hF v))
  have hbase_data (v : GlobalFunctionFieldPlace k_F F) :=
    localEmbed_self_range_eq_base hF v (W (placeEquiv hF v)) (hW (placeEquiv hF v))
      (ι_v v) (hιv_cont v) (hιv_alg v) (hιv_int v) (hιv_unit v)
  choose inv_v hinv_ι hι_inv _ _ hinv_cont using fun v : GlobalFunctionFieldPlace k_F F =>
    (hbase_data v).2.2
  choose ι_E hιE_cont hιE_alg hιE_int using
    fun (v : GlobalFunctionFieldPlace k_F F) (γ : E ≃ₐ[F] E) =>
      exists_localEmbed hE (placeEquiv hF v) (W (placeEquiv hF v)) (hW (placeEquiv hF v)) γ
  have hιE_unit (v : GlobalFunctionFieldPlace k_F F) (γ : E ≃ₐ[F] E)
      (u : (placeAbove hE (placeEquiv hF v) (W (placeEquiv hF v)) (hW (placeEquiv hF v)) γ).localFieldˣ)
      (hu : u ∈ localUnits _) :
      Valued.v (R := Ev (W (placeEquiv hF v))) (ι_E v γ u.val) = 1 := by
    have hle1 : Valued.v (R := Ev (W (placeEquiv hF v))) (ι_E v γ u.val) ≤ 1 := hιE_int v γ u.val hu.1
    have hle2 : Valued.v (R := Ev (W (placeEquiv hF v))) (ι_E v γ u⁻¹.val) ≤ 1 := hιE_int v γ u⁻¹.val hu.2
    have hne : ι_E v γ u.val ≠ 0 := (map_ne_zero (ι_E v γ)).mpr u.ne_zero
    rw [Units.val_inv_eq_inv_val, map_inv₀, map_inv₀,
      inv_le_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hne))] at hle2
    exact le_antisymm hle1 hle2
  have hdGal_dichot (v : GlobalFunctionFieldPlace k_F F) :
      TorD.dGal E (W (placeEquiv hF v)) = ⊥ ∨ TorD.dGal E (W (placeEquiv hF v)) = ⊤ := by
    have hdvd : Nat.card (TorD.dGal E (W (placeEquiv hF v))) ∣ q :=
      hdeg ▸ Subgroup.card_subgroup_dvd_card (TorD.dGal E (W (placeEquiv hF v)))
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | hq'
    · left; exact Subgroup.eq_bot_of_card_eq _ h1
    · right; exact Subgroup.eq_top_of_card_eq _ (hq'.trans hdeg.symm)
  let wPlace (v : GlobalFunctionFieldPlace k_F F) (γ : E ≃ₐ[F] E) : GlobalFunctionFieldPlace k_E E :=
    placeAbove hE (placeEquiv hF v) (W (placeEquiv hF v)) (hW (placeEquiv hF v)) γ
  let P_loc (v : GlobalFunctionFieldPlace k_F F) (a : (FunctionFieldAdeleRing k_E E)ˣ) :
      Ev (W (placeEquiv hF v)) :=
    ∏ γ : E ≃ₐ[F] E, ι_E v γ (ideleGroupEquiv k_E E a (wPlace v γ)).val
  have hP_ne (v : GlobalFunctionFieldPlace k_F F) (a : (FunctionFieldAdeleRing k_E E)ˣ) :
      P_loc v a ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun γ _ => (map_ne_zero (ι_E v γ)).mpr (ideleGroupEquiv k_E E a (wPlace v γ)).ne_zero
  have hP_mem_base (v : GlobalFunctionFieldPlace k_F F) (a : (FunctionFieldAdeleRing k_E E)ˣ) :
      P_loc v a ∈ closure (Set.range fun t : F => incV (W (placeEquiv hF v)) (algebraMap F (BF F) t)) := by
    let V := W (placeEquiv hF v)
    let base := closure (Set.range fun t : F => incV V (algebraMap F (BF F) t))
    have hrange_eq : Set.range (ι_v v) = base := (hbase_data v).2.1
    have hbase_mul : ∀ x ∈ base, ∀ y ∈ base, x * y ∈ base := by
      intro x hx y hy
      have hx' : x ∈ Set.range (ι_v v) := hrange_eq.symm ▸ hx
      have hy' : y ∈ Set.range (ι_v v) := hrange_eq.symm ▸ hy
      obtain ⟨ax, rfl⟩ := hx'; obtain ⟨ay, rfl⟩ := hy'
      exact hrange_eq ▸ ⟨ax * ay, map_mul (ι_v v) ax ay⟩
    have hbase_one : (1 : Ev V) ∈ base := hrange_eq ▸ ⟨1, map_one (ι_v v)⟩
    rcases hdGal_dichot v with hbot | htop
    · have hfac_base (γ : E ≃ₐ[F] E) (z : (wPlace v γ).localField) : ι_E v γ z ∈ base := by
        have hcl : IsClosed ((ι_E v γ) ⁻¹' base) := isClosed_closure.preimage (hιE_cont v γ)
        refine closure_minimal ?_ hcl ((wPlace v γ).algebraMap_denseRange z)
        rintro _ ⟨x, rfl⟩
        rw [Set.mem_preimage, hιE_alg v γ x]
        exact mem_base_of_dGal_eq_bot p E (placeEquiv hF v) V (hW (placeEquiv hF v)) hbot (γ x)
      have hprod_base (T : Finset (E ≃ₐ[F] E)) :
          (∏ γ ∈ T, ι_E v γ (ideleGroupEquiv k_E E a (wPlace v γ)).val) ∈ base := by
        induction T using Finset.induction_on with
        | empty => simpa using hbase_one
        | insert γ T hγ ih => rw [Finset.prod_insert hγ]; exact hbase_mul _ (hfac_base γ _) _ ih
      exact hprod_base Finset.univ
    · obtain ⟨alg, _, _, _, hnorm⟩ :=
        nonsplit_local_extension_norm p q hq hF E hdeg hE v V (hW (placeEquiv hF v)) htop
          (ι_v v) (hιv_cont v) (hιv_alg v) (hιv_int v) (hιv_unit v)
          (ι_E v) (hιE_cont v) (hιE_alg v) (hιE_int v)
      let w₀ := wPlace v 1
      let y : w₀.localField := (ideleGroupEquiv k_E E a w₀).val
      have hP_eq : P_loc v a = ι_v v (@Algebra.norm v.localField w₀.localField _ _ alg y) := by
        rw [hnorm y]
        refine Finset.prod_congr rfl fun γ _ => ?_
        have hweq : wPlace v γ = w₀ :=
          (placeAbove_eq_one_iff p hE (placeEquiv hF v) V (hW (placeEquiv hF v)) γ).mpr
            (htop ▸ Subgroup.mem_top γ)
        exact congrArg (ι_E v γ) (cast_idele_eval hweq a)
      rw [hP_eq]
      have hm : ι_v v (@Algebra.norm v.localField w₀.localField _ _ alg y) ∈ Set.range (ι_v v) := ⟨_, rfl⟩
      rwa [hrange_eq] at hm
  let nmCoord (v : GlobalFunctionFieldPlace k_F F) (a : (FunctionFieldAdeleRing k_E E)ˣ) : v.localFieldˣ :=
    Units.mk0 (inv_v v (P_loc v a)) (fun h0 => hP_ne v a (by
      rw [← hι_inv v _ (hP_mem_base v a), h0, map_zero]))
  have hnmCoord_ι (v : GlobalFunctionFieldPlace k_F F) (a : (FunctionFieldAdeleRing k_E E)ˣ) :
      ι_v v (nmCoord v a).val = P_loc v a := hι_inv v _ (hP_mem_base v a)
  have hnmCoord_mul (v : GlobalFunctionFieldPlace k_F F) (a b : (FunctionFieldAdeleRing k_E E)ˣ) :
      nmCoord v (a * b) = nmCoord v a * nmCoord v b := by
    apply Units.ext
    apply (ι_v v).injective
    rw [Units.val_mul, map_mul, hnmCoord_ι, hnmCoord_ι, hnmCoord_ι]
    simp only [P_loc, map_mul]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun γ _ => ?_
    change ι_E v γ (ideleGroupEquiv k_E E a (wPlace v γ) * ideleGroupEquiv k_E E b (wPlace v γ)).val = _
    rw [Units.val_mul, map_mul]
  have hnmCoord_one (v : GlobalFunctionFieldPlace k_F F) : nmCoord v 1 = 1 := by
    apply Units.ext
    apply (ι_v v).injective
    rw [Units.val_one, map_one, hnmCoord_ι]
    simp [P_loc]
  have hnmCoord_unit (v : GlobalFunctionFieldPlace k_F F) (a : (FunctionFieldAdeleRing k_E E)ˣ)
      (ha : ∀ γ : E ≃ₐ[F] E, ideleGroupEquiv k_E E a (wPlace v γ) ∈ localUnits (wPlace v γ)) :
      nmCoord v a ∈ localUnits v := by
    rw [← hιv_unit v, hnmCoord_ι]
    simp only [P_loc, map_prod]
    exact Finset.prod_eq_one fun γ _ => hιE_unit v γ _ (ha γ)
  have hnm_cofin (a : (FunctionFieldAdeleRing k_E E)ˣ) :
      ∀ᶠ v in Filter.cofinite, nmCoord v a ∈ localUnits v := by
    have hfin_E : {w : GlobalFunctionFieldPlace k_E E | ideleGroupEquiv k_E E a w ∉ localUnits w}.Finite :=
      Filter.eventually_cofinite.mp (ideleGroupEquiv k_E E a).2
    have hsub_fin : {v : GlobalFunctionFieldPlace k_F F |
        ∃ w ∈ {w | ideleGroupEquiv k_E E a w ∉ localUnits w},
          w.valSubring.comap (algebraMap F E) = v.valSubring}.Finite := by
      have heq : {v : GlobalFunctionFieldPlace k_F F |
          ∃ w ∈ {w | ideleGroupEquiv k_E E a w ∉ localUnits w},
            w.valSubring.comap (algebraMap F E) = v.valSubring} =
          ⋃ w ∈ {w | ideleGroupEquiv k_E E a w ∉ localUnits w},
            {v : GlobalFunctionFieldPlace k_F F | w.valSubring.comap (algebraMap F E) = v.valSubring} := by
        ext v; simp
      rw [heq]
      refine hfin_E.biUnion fun w _ => Set.Subsingleton.finite fun v₁ hv₁ v₂ hv₂ =>
        GlobalFunctionFieldPlace.ext_valSubring (hv₁.symm.trans hv₂)
    rw [Filter.eventually_cofinite]
    refine hsub_fin.subset fun v hv => ?_
    by_contra hnot
    apply hv
    apply hnmCoord_unit v a
    intro γ
    by_contra hnot_u
    exact hnot ⟨wPlace v γ, hnot_u, placeAbove_comap hE (placeEquiv hF v) (W (placeEquiv hF v)) (hW _) γ⟩
  let Nm_raw (a : (FunctionFieldAdeleRing k_E E)ˣ) :
      RestrictedProduct (fun v : GlobalFunctionFieldPlace k_F F => v.localFieldˣ)
        (fun v => (localUnits v : Set v.localFieldˣ)) Filter.cofinite :=
    ⟨fun v => nmCoord v a, hnm_cofin a⟩
  let Nm : (FunctionFieldAdeleRing k_E E)ˣ →* (FunctionFieldAdeleRing k_F F)ˣ :=
    { toFun := fun a => (ideleGroupEquiv k_F F).symm (Nm_raw a)
      map_one' := by
        rw [← map_one (ideleGroupEquiv k_F F).symm]
        congr 1; apply RestrictedProduct.ext; intro v; exact hnmCoord_one v
      map_mul' := fun a b => by
        rw [← map_mul (ideleGroupEquiv k_F F).symm]
        congr 1; apply RestrictedProduct.ext; intro v; exact hnmCoord_mul v a b }
  have hNm_eval (a : (FunctionFieldAdeleRing k_E E)ˣ) (v : GlobalFunctionFieldPlace k_F F) :
      ideleGroupEquiv k_F F (Nm a) v = nmCoord v a := by
    change (ideleGroupEquiv k_F F ((ideleGroupEquiv k_F F).symm (Nm_raw a))) v = nmCoord v a
    rw [MulEquiv.apply_symm_apply]; rfl
  -- Continuity of `Nm` via `integralUnits` open subgroup + `RestrictedProduct.continuous_inclusion`.
  have hNm_cont : Continuous Nm := by
    apply continuous_of_continuousAt_one Nm
    rw [ContinuousAt, map_one]
    intro U hU
    let intE := integralUnits k_E E
    have hintE_eq : intE = level (∅ : Finset (GlobalFunctionFieldPlace k_E E)) ⊤ := by
      ext x
      simp [intE, integralUnits, level, RestrictedProductLevelSplit.fullLevel]
    have hintE_open : IsOpen (intE : Set (FunctionFieldAdeleRing k_E E)ˣ) := by
      rw [hintE_eq]; exact level_open ∅ ⊤ isOpen_univ
    have ha_unit (a : intE) (w : GlobalFunctionFieldPlace k_E E) :
        ideleGroupEquiv k_E E a.val w ∈ localUnits w := by
      have ha' : a.val ∈ level (∅ : Finset (GlobalFunctionFieldPlace k_E E)) ⊤ := hintE_eq ▸ a.property
      rw [mem_level] at ha'
      exact ha'.2 w (Finset.notMem_empty w)
    have hcoord_cont (v : GlobalFunctionFieldPlace k_F F) :
        Continuous (fun a : (FunctionFieldAdeleRing k_E E)ˣ => nmCoord v a) := by
      have hP_cont : Continuous (fun a : (FunctionFieldAdeleRing k_E E)ˣ => P_loc v a) := by
        have hfac (γ : E ≃ₐ[F] E) : Continuous (fun a : (FunctionFieldAdeleRing k_E E)ˣ =>
            ι_E v γ (ideleGroupEquiv k_E E a (wPlace v γ)).val) :=
          (hιE_cont v γ).comp (Units.continuous_val.comp
            ((RestrictedProduct.continuous_eval (wPlace v γ)).comp (ideleGroupEquiv_continuous k_E E)))
        have hprod_cont : ∀ (T : Finset (E ≃ₐ[F] E)),
            Continuous (fun a : (FunctionFieldAdeleRing k_E E)ˣ =>
              ∏ γ ∈ T, ι_E v γ (ideleGroupEquiv k_E E a (wPlace v γ)).val) := by
          intro T
          induction T using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert γ T hγ ih =>
            simp_rw [Finset.prod_insert hγ]
            exact (hfac γ).mul ih
        exact hprod_cont Finset.univ
      have hval_cont : Continuous (fun a : (FunctionFieldAdeleRing k_E E)ˣ => (nmCoord v a).val) :=
        (hinv_cont v).comp_continuous hP_cont (hP_mem_base v)
      have hinv_val_cont : Continuous (fun a : (FunctionFieldAdeleRing k_E E)ˣ => (nmCoord v a)⁻¹.val) := by
        have heq : (fun a : (FunctionFieldAdeleRing k_E E)ˣ => (nmCoord v a)⁻¹.val) =
            (fun a => (nmCoord v a⁻¹).val) := by
          ext a
          have h1 : nmCoord v a⁻¹ = (nmCoord v a)⁻¹ := by
            apply eq_inv_of_mul_eq_one_left
            rw [← hnmCoord_mul, inv_mul_cancel, hnmCoord_one]
          rw [h1]
        rw [heq]
        exact hval_cont.comp continuous_inv
      exact Units.continuous_iff.mpr ⟨hval_cont, hinv_val_cont⟩
    let g_top : intE → RestrictedProduct (fun v : GlobalFunctionFieldPlace k_F F => v.localFieldˣ)
        (fun v => (v.localIntegers.units : Set v.localFieldˣ)) ⊤ :=
      fun a => ⟨fun v => nmCoord v a.val, Filter.eventually_top.mpr fun v =>
        hnmCoord_unit v a.val fun γ => ha_unit a (wPlace v γ)⟩
    have hg_top_cont : Continuous g_top :=
      RestrictedProduct.continuous_rng_of_top.mpr (continuous_pi fun v => (hcoord_cont v).comp continuous_subtype_val)
    have hNm_sub_cont : Continuous (fun a : intE => Nm a.val) := by
      have heq : (fun a : intE => Nm a.val) =
          (ideleGroupEquiv k_F F).symm ∘
            RestrictedProduct.inclusion (fun v : GlobalFunctionFieldPlace k_F F => v.localFieldˣ)
              (fun v => (v.localIntegers.units : Set v.localFieldˣ))
              (le_top : Filter.cofinite ≤ ⊤) ∘ g_top := by
        ext a : 1
        apply (ideleGroupEquiv k_F F).injective
        apply RestrictedProduct.ext; intro v
        rw [hNm_eval]; rfl
      rw [heq]
      exact (ideleGroupEquiv_symm_continuous k_F F).comp
        ((RestrictedProduct.continuous_inclusion (le_top : Filter.cofinite ≤ ⊤)).comp hg_top_cont)
    have hmem_int : (fun a : intE => Nm a.val) ⁻¹' U ∈ 𝓝 (1 : intE) :=
      hNm_sub_cont.continuousAt.preimage_mem_nhds (by simpa using hU)
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at hmem_int
    obtain ⟨V, hV_nhds, hV_sub⟩ := hmem_int
    change Nm ⁻¹' U ∈ 𝓝 (1 : (FunctionFieldAdeleRing k_E E)ˣ)
    refine Filter.mem_of_superset (Filter.inter_mem hV_nhds (hintE_open.mem_nhds intE.one_mem)) ?_
    rintro a ⟨haV, haInt⟩
    change Nm a ∈ U
    exact @hV_sub ⟨a, haInt⟩ haV
  -- Property 2: Global norm compatibility.
  have hNm_glob (z : Eˣ) : ∃ hz : Algebra.norm F z.val ≠ 0,
      Nm (diagonalUnitsEmbedding hE z) = diagonalUnitsEmbedding hF (Units.mk0 (Algebra.norm F z.val) hz) := by
    have hz : Algebra.norm F z.val ≠ 0 := by
      intro h0
      have h1 := Algebra.norm_eq_prod_automorphisms F z.val
      rw [h0, map_zero] at h1
      exact Finset.prod_ne_zero_iff.mpr (fun γ _ => (map_ne_zero γ).mpr z.ne_zero) h1.symm
    refine ⟨hz, ?_⟩
    apply (ideleGroupEquiv k_F F).injective
    apply RestrictedProduct.ext; intro v
    rw [hNm_eval]
    apply Units.ext
    apply (ι_v v).injective
    rw [hnmCoord_ι]
    change ∏ γ : E ≃ₐ[F] E, ι_E v γ (algebraMap E (wPlace v γ).localField z.val) =
      ι_v v (algebraMap F v.localField (Algebra.norm F z.val))
    dsimp only [wPlace]
    simp_rw [hιE_alg v]
    rw [hιv_alg v]
    have hnorm : algebraMap F (BF F) (Algebra.norm F z.val) = ∏ γ : E ≃ₐ[F] E, (γ z.val : BF F) := by
      have h1 := congrArg E.val (Algebra.norm_eq_prod_automorphisms F z.val)
      rw [map_prod] at h1
      exact h1
    rw [hnorm]
    change ∏ γ : E ≃ₐ[F] E, LB4.inc (W (placeEquiv hF v)) (γ z.val : BF F) =
      LB4.inc (W (placeEquiv hF v)) (∏ γ : E ≃ₐ[F] E, (γ z.val : BF F))
    rw [map_prod]
  -- Property 3: `Nm (ideleSingle w u)` for `w ∣ v`.
  have hNm_single_ne (v v' : GlobalFunctionFieldPlace k_F F) (w : GlobalFunctionFieldPlace k_E E)
      (hw : w.valSubring.comap (algebraMap F E) = v.valSubring) (hne : v' ≠ v) (u : w.localFieldˣ) :
      nmCoord v' (ideleSingle k_E E w u) = 1 := by
    apply Units.ext
    apply (ι_v v').injective
    rw [hnmCoord_ι, Units.val_one, map_one]
    apply Finset.prod_eq_one
    intro γ _
    have hw_ne : wPlace v' γ ≠ w := by
      intro heq
      have h1 : (wPlace v' γ).valSubring.comap (algebraMap F E) = v'.valSubring :=
        placeAbove_comap hE (placeEquiv hF v') (W (placeEquiv hF v')) (hW _) γ
      rw [heq, hw] at h1
      exact hne (GlobalFunctionFieldPlace.ext_valSubring h1.symm)
    rw [ideleSingle_apply_ne hw_ne, Units.val_one, map_one]
  have hNm_single_eq (v : GlobalFunctionFieldPlace k_F F) (w : GlobalFunctionFieldPlace k_E E)
      (hw : w.valSubring.comap (algebraMap F E) = v.valSubring) (u : w.localFieldˣ) :
      Nm (ideleSingle k_E E w u) = ideleSingle k_F F v (nmCoord v (ideleSingle k_E E w u)) := by
    apply (ideleGroupEquiv k_F F).injective
    apply RestrictedProduct.ext; intro v'
    rw [hNm_eval]
    by_cases hvv' : v' = v
    · subst hvv'; rw [ideleSingle_apply_self]
    · rw [ideleSingle_apply_ne hvv', hNm_single_ne v v' w hw hvv' u]
  have hNm_unram_unit (v : GlobalFunctionFieldPlace k_F F) (w : GlobalFunctionFieldPlace k_E E)
      (hw : w.valSubring.comap (algebraMap F E) = v.valSubring)
      (u : w.localFieldˣ) (hu : u ∈ localUnits w) :
      ∃ u' ∈ localUnits v, Nm (ideleSingle k_E E w u) = ideleSingle k_F F v u' := by
    refine ⟨nmCoord v (ideleSingle k_E E w u), ?_, hNm_single_eq v w hw u⟩
    apply hnmCoord_unit
    intro γ
    by_cases hweq : wPlace v γ = w
    · subst hweq; rwa [ideleSingle_apply_self]
    · rw [ideleSingle_apply_ne hweq]; exact (localUnits _).one_mem
  -- Property 4: Unramified uniformizer degree formula (fast via `unramified_uniformizer_val_eq`!).
  have hNm_unram_unif (v : GlobalFunctionFieldPlace k_F F) (w : GlobalFunctionFieldPlace k_E E)
      (hw : w.valSubring.comap (algebraMap F E) = v.valSubring)
      (hinert : ∀ s ∈ (W (placeEquiv hF v)).inertiaSubgroup F, s.val ∈ E.fixingSubgroup) :
      ∃ u' ∈ localUnits v,
        Nm (ideleSingle k_E E w (uniformizerAt hE w)) =
          ideleSingle k_F F v ((uniformizerAt hF v) ^ (Nat.card (TorD.dGal E (W (placeEquiv hF v)))) * u') := by
    let pv := placeEquiv hF v
    let V := W pv
    let d := Nat.card (TorD.dGal E V)
    let x_v := nmCoord v (ideleSingle k_E E w (uniformizerAt hE w))
    suffices hord : ordAt hF v x_v = (d : ℤ) by
      let u' : v.localFieldˣ := ((uniformizerAt hF v) ^ d)⁻¹ * x_v
      have hu' : u' ∈ localUnits v := by
        rw [← ordAt_eq_zero_iff hF v, ordAt_mul, ordAt_inv_eq hF v, ← zpow_natCast, ordAt_zpow,
          ordAt_uniformizerAt, mul_one, hord, neg_add_cancel]
      refine ⟨u', hu', ?_⟩
      rw [hNm_single_eq v w hw]
      congr 1; exact (mul_inv_cancel_left (uniformizerAt hF v ^ d) x_v).symm
    have hγ_unif_val (γ : E ≃ₐ[F] E) :
        Valued.v (R := Ev V) (ι_E v γ (uniformizerAt hE (wPlace v γ)).val) =
          Valued.v (R := Ev V) (ι_v v (uniformizerAt hF v).val) :=
      unramified_uniformizer_val_eq p hF E hE v V (hW pv) hinert (ι_v v) (hιv_alg v) (hιv_unit v)
        (ι_E v) (hιE_alg v) (hιE_unit v) γ
    obtain ⟨γ₀, hγ₀⟩ := galois_place_transitive hE pv V (hW pv) w hw
    have hcnt : (Finset.univ.filter (fun γ : E ≃ₐ[F] E => wPlace v γ = w)).card = d := by
      have hfilt : Finset.univ.filter (fun γ : E ≃ₐ[F] E => wPlace v γ = w) =
          Finset.univ.image (fun δ : TorD.dGal E V => δ.val * γ₀) := by
        ext γ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hweq
          have h1 : wPlace v (γ * γ₀⁻¹) = wPlace v 1 := by
            have h2 : placePullback hE γ₀⁻¹ (wPlace v γ) = placePullback hE γ₀⁻¹ w := congrArg _ hweq
            rw [hγ₀] at h2
            have hp1 : wPlace v γ = placePullback hE γ (wPlace v 1) := by
              simpa [wPlace] using (placePullback_placeAbove hE pv V (hW pv) γ).symm
            have hp0 : placeAbove hE pv V (hW pv) γ₀ = placePullback hE γ₀ (wPlace v 1) := by
              simpa [wPlace] using (placePullback_placeAbove hE pv V (hW pv) γ₀).symm
            rw [hp1, hp0, ← placePullback_mul, ← placePullback_mul, mul_inv_cancel, placePullback_one] at h2
            have hp2 : wPlace v (γ * γ₀⁻¹) = placePullback hE (γ * γ₀⁻¹) (wPlace v 1) := by
              simpa [wPlace] using (placePullback_placeAbove hE pv V (hW pv) (γ * γ₀⁻¹)).symm
            exact hp2.trans h2
          have hmem : γ * γ₀⁻¹ ∈ TorD.dGal E V :=
            (placeAbove_eq_one_iff p hE pv V (hW pv) (γ * γ₀⁻¹)).mp h1
          exact ⟨⟨γ * γ₀⁻¹, hmem⟩, by simp⟩
        · rintro ⟨δ, rfl⟩
          have h1 : wPlace v δ.val = wPlace v 1 :=
            (placeAbove_eq_one_iff p hE pv V (hW pv) δ.val).mpr δ.property
          rw [hγ₀]
          have hp1 : wPlace v (δ.val * γ₀) = placePullback hE (δ.val * γ₀) (wPlace v 1) := by
            simpa [wPlace] using (placePullback_placeAbove hE pv V (hW pv) (δ.val * γ₀)).symm
          have hp2 : placeAbove hE pv V (hW pv) γ₀ = placePullback hE γ₀ (wPlace v 1) := by
            simpa [wPlace] using (placePullback_placeAbove hE pv V (hW pv) γ₀).symm
          have hp3 : wPlace v δ.val = placePullback hE δ.val (wPlace v 1) := by
            simpa [wPlace] using (placePullback_placeAbove hE pv V (hW pv) δ.val).symm
          rw [hp1, hp2, placePullback_mul, ← hp3, h1]
      rw [hfilt, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (mul_right_cancel h)),
        Finset.card_univ, ← Nat.card_eq_fintype_card]
    have hval_xv : Valued.v (R := Ev V) (ι_v v x_v.val) =
        Valued.v (R := Ev V) (ι_v v (uniformizerAt hF v).val) ^ d := by
      rw [hnmCoord_ι]
      change Valued.v (∏ γ : E ≃ₐ[F] E, ι_E v γ (ideleGroupEquiv k_E E (ideleSingle k_E E w (uniformizerAt hE w)) (wPlace v γ)).val) = _
      rw [map_prod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun γ : E ≃ₐ[F] E => wPlace v γ = w)]
      have hnot_prod : ∏ γ ∈ Finset.univ.filter (fun γ : E ≃ₐ[F] E => ¬ wPlace v γ = w),
          Valued.v (R := Ev V) (ι_E v γ (ideleGroupEquiv k_E E (ideleSingle k_E E w (uniformizerAt hE w)) (wPlace v γ)).val) = 1 := by
        apply Finset.prod_eq_one
        intro γ hγ
        have hne : wPlace v γ ≠ w := (Finset.mem_filter.mp hγ).2
        rw [ideleSingle_apply_ne hne, Units.val_one, map_one, map_one]
      rw [hnot_prod, mul_one]
      have hyes_prod : ∀ γ ∈ Finset.univ.filter (fun γ : E ≃ₐ[F] E => wPlace v γ = w),
          Valued.v (R := Ev V) (ι_E v γ (ideleGroupEquiv k_E E (ideleSingle k_E E w (uniformizerAt hE w)) (wPlace v γ)).val) =
            Valued.v (R := Ev V) (ι_v v (uniformizerAt hF v).val) := by
        intro γ hγ
        have heq : wPlace v γ = w := (Finset.mem_filter.mp hγ).2
        have h1 := hγ_unif_val γ
        cases heq
        rwa [ideleSingle_apply_self]
      rw [Finset.prod_congr rfl hyes_prod, Finset.prod_const, hcnt]
    have hval_xv' : Valued.v x_v.val = Valued.v (uniformizerAt hF v).val ^ (d : ℤ) := by
      have hle := ((hbase_data v).1 x_v.val d).mp (by rw [hval_xv, zpow_natCast])
      have hge : Valued.v (uniformizerAt hF v).val ^ (d : ℤ) ≤ Valued.v x_v.val := by
        by_contra hlt
        push Not at hlt
        have hord_gt : (d : ℤ) < ordAt hF v x_v := by
          rw [val_eq_zpow_ordAt hF v x_v] at hlt
          exact (zpow_right_strictAnti₀ (zero_lt_iff.mpr (val_uniformizerAt_ne_zero hF v))
            (val_uniformizerAt_lt_one hF v)).lt_iff_gt.mp hlt
        have hle_succ : Valued.v x_v.val ≤ Valued.v (uniformizerAt hF v).val ^ ((d : ℤ) + 1) := by
          rw [val_eq_zpow_ordAt hF v x_v]
          exact (zpow_right_strictAnti₀ (zero_lt_iff.mpr (val_uniformizerAt_ne_zero hF v))
            (val_uniformizerAt_lt_one hF v)).antitone (by omega)
        have hle_V := ((hbase_data v).1 x_v.val ((d : ℤ) + 1)).mpr hle_succ
        rw [hval_xv, zpow_add₀ ((map_ne_zero _).mpr ((map_ne_zero (ι_v v)).mpr (uniformizerAt hF v).ne_zero)),
          zpow_natCast, zpow_one] at hle_V
        have hιϖ_lt : Valued.v (R := Ev V) (ι_v v (uniformizerAt hF v).val) < 1 := by
          have hle1 := hιv_int v (uniformizerAt hF v).val (val_uniformizerAt_lt_one hF v).le
          have hne1 : Valued.v (R := Ev V) (ι_v v (uniformizerAt hF v).val) ≠ 1 := fun h1 => by
            have := (ordAt_eq_zero_iff hF v _).mpr ((hιv_unit v _).mp h1)
            rw [ordAt_uniformizerAt] at this; exact one_ne_zero this
          exact lt_of_le_of_ne hle1 hne1
        have hpos_d : 0 < Valued.v (R := Ev V) (ι_v v (uniformizerAt hF v).val) ^ d :=
          pow_pos (zero_lt_iff.mpr ((map_ne_zero _).mpr ((map_ne_zero (ι_v v)).mpr (uniformizerAt hF v).ne_zero))) d
        have hlt_V : Valued.v (R := Ev V) (ι_v v (uniformizerAt hF v).val) ^ d *
            Valued.v (R := Ev V) (ι_v v (uniformizerAt hF v).val) <
            Valued.v (R := Ev V) (ι_v v (uniformizerAt hF v).val) ^ d * 1 :=
          mul_lt_mul_of_pos_left hιϖ_lt hpos_d
        rw [mul_one] at hlt_V
        exact not_lt_of_ge hle_V hlt_V
      exact le_antisymm hle hge
    rw [val_eq_zpow_ordAt hF v x_v] at hval_xv'
    exact (zpow_right_strictAnti₀ (zero_lt_iff.mpr (val_uniformizerAt_ne_zero hF v))
      (val_uniformizerAt_lt_one hF v)).injective hval_xv'
  -- Property 5: Local norm compatibility (split & nonsplit).
  refine ⟨Nm, hNm_cont, hNm_glob, hNm_unram_unit, hNm_unram_unif, fun v => ⟨fun hbot u => ?_, fun htop => ?_⟩⟩
  · let V := W (placeEquiv hF v)
    let w₀ := wPlace v 1
    obtain ⟨emb, _, _, hι1_emb⟩ :=
      localEmbed_of_placeAbove hF E hE v V (hW _) (ι_v v) (hιv_cont v) (hιv_alg v)
        (ι_E v 1) (hιE_cont v 1) (fun x => by simpa using hιE_alg v 1 x)
    refine ⟨Units.map emb.toMonoidHom u, ?_⟩
    rw [hNm_single_eq v w₀ (placeAbove_comap hE (placeEquiv hF v) V (hW _) 1)]
    congr 1
    apply Units.ext
    apply (ι_v v).injective
    rw [hnmCoord_ι]
    change ∏ γ : E ≃ₐ[F] E, ι_E v γ (ideleGroupEquiv k_E E (ideleSingle k_E E w₀ (Units.map emb.toMonoidHom u)) (wPlace v γ)).val = ι_v v u.val
    rw [Finset.prod_eq_single (1 : E ≃ₐ[F] E)]
    · rw [ideleSingle_apply_self]
      exact hι1_emb u.val
    · intro γ _ hγ1
      have hne : wPlace v γ ≠ w₀ := fun heq => hγ1 (Subgroup.mem_bot.mp
        (hbot ▸ (placeAbove_eq_one_iff p hE (placeEquiv hF v) V (hW _) γ).mp heq))
      rw [ideleSingle_apply_ne hne, Units.val_one, map_one]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · let V := W (placeEquiv hF v)
    let w₀ := wPlace v 1
    obtain ⟨alg, halg_map, hfd, hrank, hnorm⟩ :=
      nonsplit_local_extension_norm p q hq hF E hdeg hE v V (hW _) htop
        (ι_v v) (hιv_cont v) (hιv_alg v) (hιv_int v) (hιv_unit v)
        (ι_E v) (hιE_cont v) (hιE_alg v) (hιE_int v)
    refine ⟨alg, halg_map, hfd, hrank, fun y => ?_⟩
    have hy_ne : @Algebra.norm v.localField w₀.localField _ _ alg y.val ≠ 0 := by
      intro h0
      have h1 := hnorm y.val
      rw [h0, map_zero] at h1
      have hprod_ne : ∏ γ : E ≃ₐ[F] E, ι_E v γ (cast (congrArg (fun u : GlobalFunctionFieldPlace k_E E => u.localField)
          ((placeAbove_eq_one_iff p hE (placeEquiv hF v) V (hW _) γ).mpr (htop ▸ Subgroup.mem_top γ)).symm) y.val) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun γ _ => (map_ne_zero (ι_E v γ)).mpr ?_
        have hweq : wPlace v γ = w₀ :=
          (placeAbove_eq_one_iff p hE (placeEquiv hF v) V (hW _) γ).mpr (htop ▸ Subgroup.mem_top γ)
        exact cast_localField_ne_zero hweq y
      exact hprod_ne h1.symm
    refine ⟨hy_ne, ?_⟩
    rw [hNm_single_eq v w₀ (placeAbove_comap hE (placeEquiv hF v) V (hW _) 1)]
    congr 1
    apply Units.ext
    apply (ι_v v).injective
    rw [hnmCoord_ι]
    change ∏ γ : E ≃ₐ[F] E, ι_E v γ (ideleGroupEquiv k_E E (ideleSingle k_E E w₀ y) (wPlace v γ)).val =
      ι_v v (@Algebra.norm v.localField w₀.localField _ _ alg y.val)
    rw [hnorm y.val]
    refine Finset.prod_congr rfl fun γ _ => ?_
    have hweq : wPlace v γ = w₀ :=
      (placeAbove_eq_one_iff p hE (placeEquiv hF v) V (hW _) γ).mpr (htop ▸ Subgroup.mem_top γ)
    exact congrArg (ι_E v γ) (ideleSingle_eval_cast hweq y)

set_option maxHeartbeats 800000 in
/-- Norm-vanishing for reciprocity characters: if `η : Aut F →* k_algˣ` factors through
a prime-degree Galois extension `E / F` and `χ` is its reciprocity character (unramified on `U`),
then `χ (Nm a) = 1` for all `a : (FunctionFieldAdeleRing k_E E)ˣ`. -/
theorem reciprocityChar_comp_norm_eq_one
    (p q : ℕ) [hp : Fact p.Prime] (_hq : Nat.Prime q)
    {F k_alg : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [Field k_alg] (ι : k_alg ≃+* ℂ)
    {k_F : Type} [Field k_F] [Algebra k_F F] [Algebra (RatFunc k_F) F]
    (hF : IsGlobalFunctionField k_F F)
    (E : IntermediateField F (BF F)) [FiniteDimensional F E] [IsGalois F E]
    (_hdeg : Nat.card (E ≃ₐ[F] E) = q)
    {k_E : Type} [Field k_E] [Algebra k_E E] [Algebra (RatFunc k_E) E]
    (hE : IsGlobalFunctionField k_E E)
    (W : PlaceF F → ValuationSubring (BF F))
    (hW : ∀ v, (W v).comap (algebraMap F (BF F)) = v.val)
    (U : Set (GlobalFunctionFieldPlace k_F F)) (hUc : Uᶜ.Finite)
    (hunram_E : ∀ v ∈ U, ∀ s ∈ (W (placeEquiv hF v)).inertiaSubgroup F, s.val ∈ E.fixingSubgroup)
    (η : (BF F ≃ₐ[F] BF F) →* k_algˣ)
    (hfac : ∀ g : BF F ≃ₐ[F] BF F, g ∈ E.fixingSubgroup → η g = 1)
    (χ : (FunctionFieldAdeleRing k_F F)ˣ →* ℂˣ)
    (hχ_lc : IsLocallyConstant χ)
    (hχ_prin : ∀ x : Fˣ, χ (diagonalUnitsEmbedding hF x) = 1)
    (hχ_unram : ∀ v ∈ U, ∀ u ∈ localUnits v, χ (ideleSingle k_F F v u) = 1)
    (hχ_frob : ∀ v ∈ U, ∀ γ : (W (placeEquiv hF v)).decompositionSubgroup F,
      (∀ x : W (placeEquiv hF v), (W (placeEquiv hF v)).valuation
        ((γ⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField v.valSubring)) < 1) →
      χ (ideleSingle k_F F v (uniformizerAt hF v)) = Units.map ι.toMonoidHom (η γ.val))
    (Nm : (FunctionFieldAdeleRing k_E E)ˣ →* (FunctionFieldAdeleRing k_F F)ˣ)
    (hNm_cont : Continuous Nm)
    (hNm_glob : ∀ z : Eˣ, ∃ hz : Algebra.norm F z.val ≠ 0,
      Nm (diagonalUnitsEmbedding hE z) = diagonalUnitsEmbedding hF (Units.mk0 (Algebra.norm F z.val) hz))
    (hNm_unit : ∀ (v : GlobalFunctionFieldPlace k_F F) (w : GlobalFunctionFieldPlace k_E E),
      w.valSubring.comap (algebraMap F E) = v.valSubring →
      ∀ u ∈ localUnits w, ∃ u' ∈ localUnits v,
        Nm (ideleSingle k_E E w u) = ideleSingle k_F F v u')
    (hNm_unif : ∀ (v : GlobalFunctionFieldPlace k_F F) (w : GlobalFunctionFieldPlace k_E E),
      w.valSubring.comap (algebraMap F E) = v.valSubring →
      (∀ s ∈ (W (placeEquiv hF v)).inertiaSubgroup F, s.val ∈ E.fixingSubgroup) →
      ∃ u' ∈ localUnits v,
        Nm (ideleSingle k_E E w (uniformizerAt hE w)) =
          ideleSingle k_F F v ((uniformizerAt hF v) ^ (Nat.card (TorD.dGal E (W (placeEquiv hF v)))) * u')) :
    ∀ a : (FunctionFieldAdeleRing k_E E)ˣ, χ (Nm a) = 1 := by
  classical
  let U_E : Set (GlobalFunctionFieldPlace k_E E) :=
    {w | ∃ v ∈ U, w.valSubring.comap (algebraMap F E) = v.valSubring}
  have hUE_cofin : U_Eᶜ.Finite := by
    have hsub : U_Eᶜ ⊆ ⋃ v ∈ Uᶜ, Set.range (placeAbove hE (placeEquiv hF v) (W (placeEquiv hF v)) (hW _)) := by
      intro w hw
      have hv_ex : ∃ v : GlobalFunctionFieldPlace k_F F, w.valSubring.comap (algebraMap F E) = v.valSubring := by
        let R := w.valSubring.comap (algebraMap F E)
        have hne_top : R ≠ ⊤ := by
          intro htop
          apply w.ne_top
          ext x
          simp only [ValuationSubring.mem_top, iff_true]
          by_contra hnot
          have hx0 : x ≠ 0 := fun h0 => hnot (h0 ▸ w.valSubring.zero_mem)
          have hinv_lt : w.valSubring.valuation x⁻¹ < 1 :=
            w.valSubring.mem_nonunits_iff.mp (w.valSubring.mem_nonunits_iff_or.mpr (Or.inr (by rwa [inv_inv])))
          obtain ⟨P, hP_mon, hP_eval⟩ := Algebra.IsIntegral.isIntegral (R := F) x
          let n := P.natDegree
          have hn_pos : 0 < n := by
            by_contra h0
            have hn0 : n = 0 := by omega
            have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_mon hn0
            rw [hP1, Polynomial.eval₂_one] at hP_eval
            exact one_ne_zero hP_eval
          have hsum_zero : x ^ n + ∑ i ∈ Finset.range n, algebraMap F E (P.coeff i) * x ^ i = 0 := by
            rw [← hP_eval, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
              show P.coeff n = 1 from hP_mon.leadingCoeff, map_one, one_mul, add_comm]
          have hdiv : (1 : E) + ∑ i ∈ Finset.range n, algebraMap F E (P.coeff i) * (x⁻¹) ^ (n - i) = 0 := by
            have hmul := congrArg (fun z : E => z * (x⁻¹) ^ n) hsum_zero
            rw [zero_mul, add_mul, Finset.sum_mul, ← mul_pow, mul_inv_cancel₀ hx0, one_pow] at hmul
            rw [← hmul]
            congr 1
            refine Finset.sum_congr rfl fun i hi => ?_
            have hilt : i < n := Finset.mem_range.mp hi
            rw [mul_assoc]
            congr 1
            have hsplit : n = i + (n - i) := (Nat.add_sub_cancel' hilt.le).symm
            conv_rhs => rw [hsplit, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow, one_mul]
          have hlt1 : w.valSubring.valuation (∑ i ∈ Finset.range n, algebraMap F E (P.coeff i) * (x⁻¹) ^ (n - i)) < 1 := by
            apply w.valSubring.valuation.map_sum_lt' zero_lt_one
            intro i hi
            have hilt : i < n := Finset.mem_range.mp hi
            rw [map_mul, map_pow]
            have hc_le : w.valSubring.valuation (algebraMap F E (P.coeff i)) ≤ 1 := by
              have hmem : P.coeff i ∈ R := by rw [htop]; trivial
              exact (w.valSubring.valuation_le_one_iff _).mpr hmem
            exact (mul_le_of_le_one_left zero_le hc_le).trans_lt
              (pow_lt_one₀ zero_le hinv_lt (Nat.sub_ne_zero_of_lt hilt))
          have h1_eq : (1 : E) = -(∑ i ∈ Finset.range n, algebraMap F E (P.coeff i) * (x⁻¹) ^ (n - i)) :=
            eq_neg_of_add_eq_zero_left hdiv
          have h1_lt : w.valSubring.valuation (1 : E) < 1 := by
            rw [h1_eq, Valuation.map_neg]; exact hlt1
          rw [map_one] at h1_lt
          exact lt_irrefl 1 h1_lt
        exact ⟨{ valSubring := R, ne_top := hne_top, isTrivialOn := by have := hF.1; infer_instance }, rfl⟩
      obtain ⟨v, hv⟩ := hv_ex
      have hv_not : v ∈ Uᶜ := fun hvU => hw ⟨v, hvU, hv⟩
      obtain ⟨γ, rfl⟩ := galois_place_transitive hE (placeEquiv hF v) (W (placeEquiv hF v)) (hW _) w hv
      exact Set.mem_biUnion hv_not ⟨γ, rfl⟩
    exact (hUc.biUnion fun v _ => Set.finite_range _).subset hsub
  exact idele_char_eq_one_of_cofinite_vanish (χ := χ.comp Nm) hE hUE_cofin (hχ_lc.comp_continuous hNm_cont)
    (fun z => by
      obtain ⟨hz, hEq⟩ := hNm_glob z
      change χ (Nm (diagonalUnitsEmbedding hE z)) = 1
      rw [hEq, hχ_prin])
    (fun w hw u => by
      obtain ⟨v, hvU, hwv⟩ := hw
      let k := ordAt hE w u
      let u0 : w.localFieldˣ := u * ((uniformizerAt hE w) ^ k)⁻¹
      have hu0 : u0 ∈ localUnits w := by
        rw [← ordAt_eq_zero_iff hE w, ordAt_mul, ordAt_inv_eq hE w, ordAt_zpow, ordAt_uniformizerAt, mul_one, add_neg_cancel]
      have hsplit : u = (uniformizerAt hE w) ^ k * u0 := by simp [u0]
      change χ (Nm (ideleSingle k_E E w u)) = 1
      rw [hsplit, map_mul, map_zpow, map_mul, map_zpow, map_mul, map_zpow]
      obtain ⟨u1, hu1, hNm_u0⟩ := hNm_unit v w hwv u0 hu0
      obtain ⟨u2, hu2, hNm_unif_w⟩ := hNm_unif v w hwv (hunram_E v hvU)
      rw [hNm_u0, hχ_unram v hvU u1 hu1, mul_one, hNm_unif_w, map_mul, map_mul,
        hχ_unram v hvU u2 hu2, mul_one, map_pow, map_pow]
      let pv := placeEquiv hF v
      let V := W pv
      have hcheb := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) F
      obtain ⟨_, _, _, _, hlift, _⟩ := hcheb.1 pv
      obtain ⟨s, hs_stab, hs_frob⟩ := hlift V (hW pv)
      have hs_dec : s ∈ V.decompositionSubgroup F :=
        TorD.preservesVal fun x hx => (hs_stab x).mpr hx
      let sD : V.decompositionSubgroup F := ⟨s, hs_dec⟩
      have hsD_frob : ∀ x : V, V.valuation ((sD⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField pv.val)) < 1 := by
        intro x
        have h1 := hs_frob (s.symm x.val) (by
          have h2 := hs_stab (s.symm x.val); rw [AlgEquiv.apply_symm_apply] at h2; exact h2.mp x.property)
        rw [AlgEquiv.apply_symm_apply] at h1
        change V.valuation (s.symm x.val - x.val ^ Nat.card (IsLocalRing.ResidueField pv.val)) < 1
        rw [← Valuation.map_neg, neg_sub]; exact h1
      rw [hχ_frob v hvU sD hsD_frob, ← map_pow, ← map_pow]
      have hs_pow_fix : sD.val ^ Nat.card (TorD.dGal E V) ∈ E.fixingSubgroup := by
        rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker, map_pow]
        let gE : TorD.dGal E V := ⟨AlgEquiv.restrictNormalHom E sD.val, sD.val, sD.property, rfl⟩
        have h1 : gE ^ Nat.card (TorD.dGal E V) = 1 := by
          rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
        exact congrArg Subtype.val h1
      rw [hfac _ hs_pow_fix, map_one, one_zpow])

end PrimeGaloisGlobalNorm

end
end GL1PrimeNorm
