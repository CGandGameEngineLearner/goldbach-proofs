-- Adapted from community proof Conjectures.LanglandsBridges.V4AdelicTorusCharacterWeilTraces.GL1PrimeLocal.
-- Source revision 320bd10fe89b69df796163865f1c9823acce835a, original SHA256 1d30cfe3355f4c0e63e399cf25f3df08198e31b9ccb5df256f82b23e4300485d.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridges.V4TorusAdelicMatrixDescent
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4WeilTraceDegreeUntwisting.GlobalNormCenterBase
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1LocalFiltration
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1ReciprocityBridge
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1NormAndReciprocity

/-!
Local embedding closedness and prime-degree local Galois norm infrastructure:
1. `localEmbed_self_range_eq_base`: proves `Set.range ι = base V` with continuous
   valuation-preserving inverse `inv : base V → v.localField`.
2. `mem_base_of_dGal_eq_bot`: when `TorD.dGal E V = ⊥`, `incV V z ∈ base V` for all `z : E`.
3. `localEmbed_of_placeAbove`: constructs the continuous local field embedding
   `emb : v.localField →+* (placeAbove hE pv V hV 1).localField` compatible with `ι_E 1` and `ι_v`.
4. `nonsplit_local_extension_norm`: when `TorD.dGal E V = ⊤` for prime-degree Galois `E / F`,
   builds `Algebra v.localField w₀.localField` of degree `q` with
   `ι_v (Algebra.norm v.localField y) = ∏ γ, ι_E γ y`.
5. `unramified_uniformizer_val_eq`: when `E / F` is unramified at `v`, every place
   `placeAbove hE pv V hV γ` has `Valued.v (ι_E γ ϖ_{w_γ}) = Valued.v (ι_v ϖ_v)`.
-/

namespace GL1PrimeLocal
noncomputable section

open Filter Topology
open LB4Liuxiv
open LB4Liuxiv.FunctionFieldWeakApproximation
open LB4Liuxiv.FunctionFieldIdeleTopology
open LB4Liuxiv.FunctionFieldIdeleDivisor
open GL1LocalFiltration
open GL1ReciprocityBridge
open GL1NormAndReciprocity
open V4WTDU.GlobalNormCenter

section LocalEmbedInverse

/-- Valuation-order compatibility, closedness of range (`= base V`), and continuous
ring-hom inverse for `ι : v.localField →+* V.valuation.Completion`. -/
theorem localEmbed_self_range_eq_base {k₀ F : Type} [Field k₀] [Field F] [Algebra k₀ F]
    [Algebra (RatFunc k₀) F] (h : IsGlobalFunctionField k₀ F)
    (v : GlobalFunctionFieldPlace k₀ F) (V : ValuationSubring (AlgebraicClosure F))
    (_hV : V.comap (algebraMap F (AlgebraicClosure F)) = v.valSubring)
    (ι : v.localField →+* V.valuation.Completion)
    (hι_cont : Continuous ι)
    (hι_alg : ∀ x : F, ι (algebraMap F v.localField x) =
      (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) x)) : V.valuation.Completion))
    (hι_int : ∀ z ∈ v.localIntegers, Valued.v (R := V.valuation.Completion) (ι z) ≤ 1)
    (hι_unit : ∀ u : v.localFieldˣ, Valued.v (R := V.valuation.Completion) (ι u.val) = 1 ↔ u ∈ localUnits v) :
    let base := closure (Set.range fun t : F =>
      (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) t)) : V.valuation.Completion))
    (∀ x : v.localField, ∀ m : ℤ,
      Valued.v (R := V.valuation.Completion) (ι x) ≤
        Valued.v (R := V.valuation.Completion) (ι (uniformizerAt h v).val) ^ m ↔
      Valued.v x ≤ Valued.v (uniformizerAt h v).val ^ m) ∧
    (Set.range ι = base) ∧
    ∃ inv : V.valuation.Completion → v.localField,
      (∀ x : v.localField, inv (ι x) = x) ∧
      (∀ z ∈ base, ι (inv z) = z) ∧
      (∀ z₁ ∈ base, ∀ z₂ ∈ base, inv (z₁ * z₂) = inv z₁ * inv z₂) ∧
      (∀ z₁ ∈ base, ∀ z₂ ∈ base, inv (z₁ + z₂) = inv z₁ + inv z₂) ∧
      ContinuousOn inv base := by
  classical
  let K := V.valuation.Completion
  let ϖ := uniformizerAt h v
  have hϖ_lt := val_uniformizerAt_lt_one h v
  have hϖ_ne := val_uniformizerAt_ne_zero h v
  have hιϖ_ne : Valued.v (R := K) (ι ϖ.val) ≠ 0 :=
    (map_ne_zero _).mpr ((map_ne_zero ι).mpr ϖ.ne_zero)
  have hιϖ_lt : Valued.v (R := K) (ι ϖ.val) < 1 := by
    have hle : Valued.v (R := K) (ι ϖ.val) ≤ 1 := hι_int ϖ.val hϖ_lt.le
    have hne1 : Valued.v (R := K) (ι ϖ.val) ≠ 1 := fun h1 => by
      have hu := (hι_unit ϖ).mp h1
      have := (ordAt_eq_zero_iff h v ϖ).mpr hu
      rw [ordAt_uniformizerAt] at this
      exact one_ne_zero this
    exact lt_of_le_of_ne hle hne1
  have hval_le_one (x : v.localField) :
      Valued.v (R := K) (ι x) ≤ 1 ↔ Valued.v x ≤ 1 := by
    refine ⟨fun hle => ?_, fun hle => hι_int x hle⟩
    by_contra hgt
    push Not at hgt
    have hx0 : x ≠ 0 := fun h0 => by rw [h0, map_zero] at hgt; exact not_lt_of_ge zero_le hgt
    let u : v.localFieldˣ := Units.mk0 x hx0
    have hord_neg : ordAt h v u < 0 := by
      have h1 : 1 < Valued.v u.val := hgt
      rw [val_eq_zpow_ordAt h v u] at h1
      conv_lhs at h1 => rw [← zpow_zero (Valued.v ϖ.val)]
      exact (zpow_right_strictAnti₀ (zero_lt_iff.mpr hϖ_ne) hϖ_lt).lt_iff_gt.mp h1
    have hinv_le : Valued.v u⁻¹.val < 1 := by
      rw [Units.val_inv_eq_inv_val, map_inv₀]
      exact inv_lt_one_of_one_lt₀ hgt
    have hιinv_le : Valued.v (R := K) (ι u⁻¹.val) ≤ 1 := hι_int u⁻¹.val hinv_le.le
    have hιinv_ne1 : Valued.v (R := K) (ι u⁻¹.val) ≠ 1 := fun h1 => by
      have hu := (hι_unit u⁻¹).mp h1
      have h0 := (ordAt_eq_zero_iff h v u⁻¹).mpr hu
      rw [ordAt_inv_eq h v] at h0; omega
    have hιinv_lt : Valued.v (R := K) (ι u⁻¹.val) < 1 := lt_of_le_of_ne hιinv_le hιinv_ne1
    have hmul : Valued.v (R := K) (ι u.val) * Valued.v (R := K) (ι u⁻¹.val) = 1 := by
      rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    have hlt1 : Valued.v (R := K) (ι u.val) * Valued.v (R := K) (ι u⁻¹.val) < 1 :=
      (mul_le_of_le_one_left zero_le hle).trans_lt hιinv_lt
    exact hlt1.ne hmul
  have hval_iff (x : v.localField) (m : ℤ) :
      Valued.v (R := K) (ι x) ≤ Valued.v (R := K) (ι ϖ.val) ^ m ↔
      Valued.v x ≤ Valued.v ϖ.val ^ m := by
    have h1 : Valued.v (R := K) (ι (x / ϖ.val ^ m)) ≤ 1 ↔ Valued.v (x / ϖ.val ^ m) ≤ 1 :=
      hval_le_one (x / ϖ.val ^ m)
    rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀,
      val_div_le_iff (zpow_ne_zero m hιϖ_ne), one_mul,
      map_div₀, map_zpow₀, val_div_le_iff (zpow_ne_zero m hϖ_ne), one_mul] at h1
    exact h1
  have hrange_closed : IsClosed (Set.range ι) := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    let f : Filter v.localField := Filter.comap ι (𝓝 z)
    have hf_ne : f.NeBot := Filter.comap_neBot_iff_frequently.mpr
      (mem_closure_iff_frequently.mp hz)
    have hf_cauchy : Cauchy f := by
      refine ⟨hf_ne, ?_⟩
      rw [(Valued.hasBasis_uniformity v.localField v.valSubring.ValueGroup).ge_iff]
      intro γ _
      obtain ⟨N, _, hN_lt⟩ := exists_unif_pow_lt_restrict h v γ
      have hpos_K : 0 < Valued.v.restrict (R := K) ((ι ϖ.val) ^ N) :=
        zero_lt_iff.mpr (by simp)
      let γK : (Valued.v (R := K)).ValueGroup₀ˣ :=
        Units.mk0 (Valued.v.restrict (R := K) ((ι ϖ.val) ^ N)) hpos_K.ne'
      let U_z : Set K := {w : K | Valued.v.restrict (R := K) (w - z) < γK.val}
      have hUz_mem : U_z ∈ 𝓝 z :=
        ((isOpen_restrict_lt γK).preimage (continuous_id.sub continuous_const)).mem_nhds
          (by change Valued.v.restrict (R := K) (z - z) < γK.val; rw [sub_self, map_zero]; exact hpos_K)
      have hpre_mem : ι ⁻¹' U_z ∈ f := Filter.mem_comap.mpr ⟨U_z, hUz_mem, subset_rfl⟩
      refine Filter.mem_of_superset (Filter.prod_mem_prod hpre_mem hpre_mem) ?_
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      change Valued.v.restrict (b - a) < γ.val
      apply hN_lt
      have hdiff_K : Valued.v (R := K) (ι (b - a)) ≤ Valued.v (R := K) (ι ϖ.val) ^ (N : ℤ) := by
        have h1 : ι (b - a) = (ι b - z) - (ι a - z) := by rw [map_sub]; ring
        rw [h1, zpow_natCast, ← map_pow]
        have ha' : Valued.v (R := K) (ι a - z) < Valued.v (R := K) ((ι ϖ.val) ^ N) :=
          (Valuation.restrict_lt_iff (v := Valued.v)).mp ha
        have hb' : Valued.v (R := K) (ι b - z) < Valued.v (R := K) ((ι ϖ.val) ^ N) :=
          (Valuation.restrict_lt_iff (v := Valued.v)).mp hb
        exact ((Valued.v.map_sub _ _).trans_lt (max_lt hb' ha')).le
      have hle := (hval_iff (b - a) N).mp hdiff_K
      rwa [zpow_natCast] at hle
    obtain ⟨x, hx⟩ := CompleteSpace.complete hf_cauchy
    have hmap_le1 : f.map ι ≤ 𝓝 (ι x) := (hι_cont.tendsto x).mono_left hx
    have hmap_le2 : f.map ι ≤ 𝓝 z := Filter.map_comap_le
    have hne_map : (f.map ι).NeBot := hf_ne.map ι
    exact ⟨x, tendsto_nhds_unique hmap_le1 hmap_le2⟩
  have hrange_eq : Set.range ι = closure (Set.range fun t : F =>
      (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) t)) : K)) := by
    apply subset_antisymm
    · rintro _ ⟨x, rfl⟩
      refine map_mem_closure hι_cont (v.algebraMap_denseRange x) ?_
      rintro _ ⟨t, rfl⟩
      rw [hι_alg t]
      exact Set.mem_range_self t
    · refine closure_minimal ?_ hrange_closed
      rintro _ ⟨t, rfl⟩
      exact ⟨algebraMap F v.localField t, hι_alg t⟩
  let base := closure (Set.range fun t : F =>
    (↑(WithVal.toVal V.valuation (algebraMap F (AlgebraicClosure F) t)) : K))
  let inv : K → v.localField := fun z =>
    if hz : z ∈ Set.range ι then hz.choose else 0
  have hinv_ι (x : v.localField) : inv (ι x) = x := by
    have hmem : ι x ∈ Set.range ι := ⟨x, rfl⟩
    simp only [inv, hmem, ↓reduceDIte]
    exact ι.injective hmem.choose_spec
  have hι_inv (z : K) (hz : z ∈ base) : ι (inv z) = z := by
    have hmem : z ∈ Set.range ι := hrange_eq.symm ▸ hz
    simp only [inv, hmem, ↓reduceDIte]
    exact hmem.choose_spec
  refine ⟨hval_iff, hrange_eq, inv, hinv_ι, hι_inv, ?_, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂
    apply ι.injective
    have hz₁' : z₁ ∈ Set.range ι := hrange_eq.symm ▸ hz₁
    have hz₂' : z₂ ∈ Set.range ι := hrange_eq.symm ▸ hz₂
    obtain ⟨a, rfl⟩ := hz₁'
    obtain ⟨b, rfl⟩ := hz₂'
    have hz₁₂ : ι a * ι b ∈ base := by
      have hm : ι a * ι b ∈ Set.range ι := ⟨a * b, map_mul ι a b⟩
      rwa [hrange_eq] at hm
    rw [map_mul, hι_inv _ hz₁₂, hι_inv _ hz₁, hι_inv _ hz₂]
  · intro z₁ hz₁ z₂ hz₂
    apply ι.injective
    have hz₁' : z₁ ∈ Set.range ι := hrange_eq.symm ▸ hz₁
    have hz₂' : z₂ ∈ Set.range ι := hrange_eq.symm ▸ hz₂
    obtain ⟨a, rfl⟩ := hz₁'
    obtain ⟨b, rfl⟩ := hz₂'
    have hz₁₂ : ι a + ι b ∈ base := by
      have hm : ι a + ι b ∈ Set.range ι := ⟨a + b, map_add ι a b⟩
      rwa [hrange_eq] at hm
    rw [map_add, hι_inv _ hz₁₂, hι_inv _ hz₁, hι_inv _ hz₂]
  · intro z hz
    rw [ContinuousWithinAt, ← tendsto_sub_nhds_zero_iff,
      (Valued.hasBasis_nhds_zero v.localField v.valSubring.ValueGroup).tendsto_right_iff]
    intro γ _
    obtain ⟨N, _, hN_lt⟩ := exists_unif_pow_lt_restrict h v γ
    have hpos_K : 0 < Valued.v.restrict (R := K) ((ι ϖ.val) ^ N) :=
      zero_lt_iff.mpr (by simp)
    let γK : (Valued.v (R := K)).ValueGroup₀ˣ :=
      Units.mk0 (Valued.v.restrict (R := K) ((ι ϖ.val) ^ N)) hpos_K.ne'
    have hU_mem : {w : K | Valued.v.restrict (R := K) (w - z) < γK.val} ∈ 𝓝[base] z :=
      nhdsWithin_le_nhds (((isOpen_restrict_lt γK).preimage
        (continuous_id.sub continuous_const)).mem_nhds
        (by change Valued.v.restrict (R := K) (z - z) < γK.val; rw [sub_self, map_zero]; exact hpos_K))
    filter_upwards [hU_mem, self_mem_nhdsWithin] with w hw hw_base
    apply hN_lt
    have hdiff_K : Valued.v (R := K) (ι (inv w - inv z)) ≤ Valued.v (R := K) (ι ϖ.val) ^ (N : ℤ) := by
      rw [map_sub, hι_inv w hw_base, hι_inv z hz, zpow_natCast, ← map_pow]
      exact ((Valuation.restrict_lt_iff (v := Valued.v)).mp hw).le
    have hle := (hval_iff (inv w - inv z) N).mp hdiff_K
    rwa [zpow_natCast] at hle

end LocalEmbedInverse

section PrimeGaloisLocal

/-- Helper to transport continuity across an equality of global places. -/
theorem cast_localField_cont {k_E E K : Type} [Field k_E] [Field E] [Algebra k_E E]
    [Algebra (RatFunc k_E) E] [TopologicalSpace K]
    {w₁ w₂ : GlobalFunctionFieldPlace k_E E} (heq : w₁ = w₂)
    (f : w₁.localField → K) (hf : Continuous f) :
    Continuous (fun z : w₂.localField =>
      f (cast (congrArg (fun u : GlobalFunctionFieldPlace k_E E => u.localField) heq.symm) z)) := by
  subst heq; exact hf

/-- Helper to transport `algebraMap` across an equality of global places. -/
theorem cast_localField_alg {k_E E : Type} [Field k_E] [Field E] [Algebra k_E E]
    [Algebra (RatFunc k_E) E]
    {w₁ w₂ : GlobalFunctionFieldPlace k_E E} (heq : w₁ = w₂) (x : E) :
    cast (congrArg (fun u : GlobalFunctionFieldPlace k_E E => u.localField) heq.symm)
      (algebraMap E w₂.localField x) = algebraMap E w₁.localField x := by
  subst heq; rfl

/-- When `TorD.dGal E V = ⊥`, every element of `E` embeds into `base V = closure (incV V '' F)`. -/
theorem mem_base_of_dGal_eq_bot (p : ℕ) [hp : Fact p.Prime]
    {F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (E : IntermediateField F (BF F)) [FiniteDimensional F E] [IsGalois F E]
    (v : PlaceF F) (V : ValuationSubring (BF F))
    (hV : V.comap (algebraMap F (BF F)) = v.val)
    (hbot : TorD.dGal E V = ⊥) (z : E) :
    incV V z.val ∈ closure (Set.range fun t : F => incV V (algebraMap F (BF F) t)) := by
  classical
  have : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  have : Finite (IsLocalRing.ResidueField v.val) := LB4.residue_finite F (ZMod p) v
  obtain ⟨t, ht⟩ := TorD.selectL p (L := E) (v := v) (V := V) hV
  let b (m : ℕ) : E := ∑ g : E ≃ₐ[F] E, g (z * t ^ (p ^ m))
  have hb_in_F (m : ℕ) : ∃ x : F, (b m : BF F) = algebraMap F (BF F) x := by
    have hfix : b m ∈ IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[F] E)) := by
      intro g
      change g.val (∑ s : E ≃ₐ[F] E, s (z * t ^ (p ^ m))) = ∑ s : E ≃ₐ[F] E, s (z * t ^ (p ^ m))
      rw [map_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft g.val) _ _ fun s => ?_
      rfl
    rw [IsGalois.fixedField_top] at hfix
    obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp hfix
    exact ⟨x, congrArg Subtype.val hx.symm⟩
  let f : E →+* Ev V := (LB4.inc V).comp E.val.toRingHom
  have htend : Tendsto (fun m : ℕ => f (b m)) atTop (𝓝 (∑ g : TorD.dGal E V, f (g.val z))) := by
    have hraw := TorD.selectSum p (v := v) (V := V) hV (fun g : E ≃ₐ[F] E => f (g z)) t ht
    convert hraw using 1
    ext m
    simp only [b, map_sum, map_mul, map_pow]
    rfl
  have hsum_eq : (∑ g : TorD.dGal E V, f (g.val z)) = incV V z.val := by
    rw [Finset.sum_eq_single (1 : TorD.dGal E V)]
    · rfl
    · intro g _ hg
      have h1 : g.val = 1 := Subgroup.mem_bot.mp (hbot ▸ g.property)
      exact (hg (Subtype.ext h1)).elim
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [hsum_eq] at htend
  refine mem_closure_of_tendsto htend (Eventually.of_forall fun m => ?_)
  obtain ⟨x, hx⟩ := hb_in_F m
  exact ⟨x, by change LB4.inc V (algebraMap F (BF F) x) = LB4.inc V (b m).val; rw [hx]⟩

/-- Continuous local field embedding `emb : v.localField →+* (placeAbove hE pv V hV 1).localField`
compatible with `algebraMap` and with `ι_E 1 ∘ emb = ι_v`. -/
theorem localEmbed_of_placeAbove {F : Type} [Field F]
    {k_F : Type} [Field k_F] [Algebra k_F F] [Algebra (RatFunc k_F) F]
    (hF : IsGlobalFunctionField k_F F)
    (E : IntermediateField F (BF F))
    {k_E : Type} [Field k_E] [Algebra k_E E] [Algebra (RatFunc k_E) E]
    (hE : IsGlobalFunctionField k_E E)
    (v : GlobalFunctionFieldPlace k_F F) (V : ValuationSubring (BF F))
    (hV : V.comap (algebraMap F (BF F)) = v.valSubring)
    (ι_v : v.localField →+* Ev V) (hιv_cont : Continuous ι_v)
    (hιv_alg : ∀ x : F, ι_v (algebraMap F v.localField x) = incV V (algebraMap F (BF F) x))
    (ι_1 : (placeAbove hE (placeEquiv hF v) V hV 1).localField →+* Ev V)
    (hι1_cont : Continuous ι_1)
    (hι1_alg : ∀ x : E, ι_1 (algebraMap E (placeAbove hE (placeEquiv hF v) V hV 1).localField x) =
      incV V (x : BF F)) :
    let w₀ := placeAbove hE (placeEquiv hF v) V hV 1
    ∃ emb : v.localField →+* w₀.localField,
      Continuous emb ∧
      (∀ x : F, emb (algebraMap F v.localField x) = algebraMap E w₀.localField (algebraMap F E x)) ∧
      (∀ t : v.localField, ι_1 (emb t) = ι_v t) := by
  let pv := placeEquiv hF v
  let w₀ := placeAbove hE pv V hV 1
  have hcomap : w₀.valSubring.comap (algebraMap F E) = v.valSubring :=
    placeAbove_comap hE pv V hV 1
  let jv := WithVal.equiv v.valSubring.valuation
  let f_emb : WithVal v.valSubring.valuation →+* w₀.localField :=
    (algebraMap E w₀.localField).comp ((algebraMap F E).comp jv.toRingHom)
  have hf_cont : Continuous f_emb := by
    apply continuous_of_continuousAt_zero
    rw [ContinuousAt, map_zero,
      (Valued.hasBasis_nhds_zero w₀.localField w₀.valSubring.ValueGroup).tendsto_right_iff]
    intro γ _
    obtain ⟨N, _, hN_lt⟩ := exists_unif_pow_lt_restrict hE w₀ γ
    have hv_dvr : IsDiscreteValuationRing v.valSubring := LB4Liuxiv.isDiscreteValuationRing v hF
    obtain ⟨π, hπ_irr⟩ := IsDiscreteValuationRing.exists_irreducible v.valSubring
    have hπ0 : (π : F) ≠ 0 := fun e => hπ_irr.ne_zero (Subtype.ext e)
    have hπ_lt_w₀ : Valued.v (algebraMap E w₀.localField (algebraMap F E π.val)) < 1 := by
      rw [w₀.valuation_algebraMap]
      have hlt_v : v.valSubring.valuation π.val < 1 :=
        (v.valSubring.valuation_lt_one_iff π).mp hπ_irr.not_isUnit
      have hinv_not : (algebraMap F E π.val)⁻¹ ∉ w₀.valSubring := by
        intro hm
        have h1 : π.val⁻¹ ∈ w₀.valSubring.comap (algebraMap F E) := by
          change algebraMap F E π.val⁻¹ ∈ w₀.valSubring; rwa [map_inv₀]
        rw [hcomap] at h1
        have hle := (v.valSubring.valuation_le_one_iff _).mpr h1
        rw [map_inv₀, inv_le_one₀ (by simp [pos_iff_ne_zero, hπ0])] at hle
        exact not_lt_of_ge hle hlt_v
      exact w₀.valSubring.mem_nonunits_iff.mp (w₀.valSubring.mem_nonunits_iff_or.mpr (Or.inr hinv_not))
    have hπ_le_unif : Valued.v (algebraMap E w₀.localField (algebraMap F E π.val)) ≤
        Valued.v (uniformizerAt hE w₀).val := (val_lt_one_iff_le_unif hE w₀ _).mp hπ_lt_w₀
    let a : F := π.val ^ N
    have ha0 : a ≠ 0 := pow_ne_zero N hπ0
    have he : ∀ᶠ x : WithVal v.valSubring.valuation in 𝓝 0,
        x / jv.symm a ∈ Valued.v.valuationSubring := by
      have ct : Continuous (fun x : WithVal v.valSubring.valuation => x / jv.symm a) :=
        continuous_id.div_const _
      apply (ct.tendsto 0).eventually
      apply (Valued.isOpen_valuationSubring _).eventually_mem
      simp only [zero_div]
      exact zero_mem _
    filter_upwards [he] with x hx
    apply hN_lt
    have hmem : jv x / a ∈ v.valSubring := by
      have h' : v.valSubring.valuation (jv (x / jv.symm a)) ≤ 1 := hx
      rw [map_div₀, RingEquiv.apply_symm_apply, v.valSubring.valuation_le_one_iff] at h'
      exact h'
    have hmem_w₀ : algebraMap F E (jv x / a) ∈ w₀.valSubring :=
      (SetLike.ext_iff.mp hcomap (jv x / a)).mpr hmem
    have hle1 : Valued.v (algebraMap E w₀.localField (algebraMap F E (jv x / a))) ≤ 1 := by
      rw [w₀.valuation_algebraMap]; exact (w₀.valSubring.valuation_le_one_iff _).mpr hmem_w₀
    have hmul : f_emb x = (algebraMap E w₀.localField (algebraMap F E π.val)) ^ N *
        algebraMap E w₀.localField (algebraMap F E (jv x / a)) := by
      change algebraMap E w₀.localField (algebraMap F E (jv x)) = _
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, mul_div_cancel₀ _ ha0]
    rw [hmul, map_mul, map_pow]
    exact (mul_le_of_le_one_right zero_le hle1).trans (pow_le_pow_left' hπ_le_unif N)
  let emb : v.localField →+* w₀.localField := UniformSpace.Completion.extensionHom f_emb hf_cont
  have hemb_cont : Continuous emb := UniformSpace.Completion.continuous_extension
  have hemb_alg (x : F) : emb (algebraMap F v.localField x) = algebraMap E w₀.localField (algebraMap F E x) :=
    UniformSpace.Completion.extensionHom_coe f_emb hf_cont (jv.symm x)
  have hι1_emb (t : v.localField) : ι_1 (emb t) = ι_v t := by
    have hcl : IsClosed {z : v.localField | ι_1 (emb z) = ι_v z} :=
      isClosed_eq (hι1_cont.comp hemb_cont) hιv_cont
    refine closure_minimal ?_ hcl (v.algebraMap_denseRange t)
    rintro _ ⟨x, rfl⟩
    rw [Set.mem_ofPred_eq, hemb_alg, hιv_alg]
    exact (hι1_alg (algebraMap F E x)).trans rfl
  exact ⟨emb, hemb_cont, hemb_alg, hι1_emb⟩

/-- Every finite-dimensional `v.localField`-subspace of `w₀.localField` (with respect to a
continuous valuation-compatible embedding `emb : v.localField →+* w₀.localField`) is closed. -/
theorem isClosed_span_of_localEmbed {k_F F k_E E : Type} [Field k_F] [Field F] [Algebra k_F F]
    [Algebra (RatFunc k_F) F] (hF : IsGlobalFunctionField k_F F)
    [Field k_E] [Field E] [Algebra k_E E] [Algebra (RatFunc k_E) E] (hE : IsGlobalFunctionField k_E E)
    (v : GlobalFunctionFieldPlace k_F F) (w₀ : GlobalFunctionFieldPlace k_E E)
    (emb : v.localField →+* w₀.localField) (hemb_cont : Continuous emb)
    (e_ram : ℕ)
    (hemb_val_pow : ∀ (x : v.localField) (M : ℕ),
      Valued.v (emb x) ≤ Valued.v (uniformizerAt hE w₀).val ^ (e_ram * M) ↔
      Valued.v x ≤ Valued.v (uniformizerAt hF v).val ^ M) :
    let _ : Algebra v.localField w₀.localField := emb.toAlgebra
    ∀ (m : ℕ) (g : Fin m → w₀.localField),
      IsClosed (Submodule.span v.localField (Set.range g) : Set w₀.localField) := by
  classical
  dsimp only
  let _ : Algebra v.localField w₀.localField := emb.toAlgebra
  let ϖ_v := uniformizerAt hF v
  let ϖ_w := uniformizerAt hE w₀
  intro m
  induction m with
  | zero =>
    intro g
    have hbot : Submodule.span v.localField (Set.range g) = ⊥ := by
      rw [Set.range_eq_empty, Submodule.span_empty]
    rw [hbot]; exact isClosed_singleton
  | succ m ih =>
    intro g
    let W_sub : Submodule v.localField w₀.localField :=
      Submodule.span v.localField (Set.range (fun i : Fin m => g i.castSucc))
    have hW_cl : IsClosed (W_sub : Set w₀.localField) := ih _
    let a := g (Fin.last m)
    by_cases ha : a ∈ W_sub
    · have heq : Submodule.span v.localField (Set.range g) = W_sub := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact Fin.lastCases ha (fun j => Submodule.subset_span ⟨j, rfl⟩) i
        · exact Submodule.span_mono fun _ ⟨j, hj⟩ => ⟨j.castSucc, hj⟩
      rw [heq]; exact hW_cl
    · have h0_not : (0 : w₀.localField) ∉ (fun x => a + x) '' (W_sub : Set w₀.localField) := by
        rintro ⟨w, hw, h0⟩
        have : a = -w := eq_neg_of_add_eq_zero_left h0
        exact ha (this ▸ W_sub.neg_mem hw)
      have hcl_shift : IsClosed ((fun x => a + x) '' (W_sub : Set w₀.localField)) := by
        have heq : (fun x => a + x) '' (W_sub : Set w₀.localField) = (fun y => y - a) ⁻¹' (W_sub : Set w₀.localField) := by
          ext y; simp only [Set.mem_image, Set.mem_preimage]
          exact ⟨fun ⟨w, hw, h⟩ => by rwa [← h, add_sub_cancel_left],
            fun h => ⟨y - a, h, by ring⟩⟩
        rw [heq]
        exact hW_cl.preimage (continuous_id.sub continuous_const)
      obtain ⟨γ, _, hγ_sub⟩ := (Valued.hasBasis_nhds_zero w₀.localField w₀.valSubring.ValueGroup).mem_iff.mp
        (hcl_shift.isOpen_compl.mem_nhds h0_not)
      obtain ⟨N0, _, hN0_lt⟩ := exists_unif_pow_lt_restrict hE w₀ γ
      have hlb (w : w₀.localField) (hw : w ∈ W_sub) : Valued.v ϖ_w.val ^ N0 < Valued.v (a + w) := by
        by_contra hle; push Not at hle
        exact hγ_sub (hN0_lt _ hle) ⟨w, hw, rfl⟩
      let S_set : Set w₀.localField :=
        {y | ∃ (c : v.localField) (w : w₀.localField), w ∈ W_sub ∧ y = emb c * a + w}
      have hspan_eq : (Submodule.span v.localField (Set.range g) : Set w₀.localField) = S_set := by
        ext y
        constructor
        · intro hy
          have hle : Submodule.span v.localField (Set.range g) ≤
              W_sub ⊔ Submodule.span v.localField {a} := by
            rw [Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            exact Fin.lastCases (Submodule.mem_sup_right (Submodule.subset_span rfl))
              (fun j => Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩)) i
          obtain ⟨w, hw, _, hca, rfl⟩ := Submodule.mem_sup.mp (hle hy)
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hca
          exact ⟨c, w, hw, add_comm _ _⟩
        · rintro ⟨c, w, hw, rfl⟩
          have hW_le : W_sub ≤ Submodule.span v.localField (Set.range g) :=
            Submodule.span_mono fun _ ⟨j, hj⟩ => ⟨j.castSucc, hj⟩
          exact Submodule.add_mem _
            (Submodule.smul_mem _ c (Submodule.subset_span ⟨Fin.last m, rfl⟩)) (hW_le hw)
      rw [hspan_eq, ← closure_subset_iff_isClosed]
      intro z hz
      have huniq (c₁ c₂ : v.localField) (w₁ w₂ : w₀.localField) (hw₁ : w₁ ∈ W_sub) (hw₂ : w₂ ∈ W_sub)
          (heq : emb c₁ * a + w₁ = emb c₂ * a + w₂) : c₁ = c₂ := by
        by_contra hne
        have hdiff : emb (c₁ - c₂) * a = w₂ - w₁ := by
          rw [map_sub, sub_mul]; linear_combination heq
        have hdiv : a = emb (c₁ - c₂)⁻¹ * (w₂ - w₁) := by
          rw [← hdiff, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), map_one, one_mul]
        exact ha (hdiv ▸ W_sub.smul_mem (c₁ - c₂)⁻¹ (W_sub.sub_mem hw₂ hw₁))
      let coord : w₀.localField → v.localField := fun y =>
        if hy : y ∈ S_set then hy.choose else 0
      have hcoord_eq (c : v.localField) (w : w₀.localField) (hw : w ∈ W_sub) :
          coord (emb c * a + w) = c := by
        have hmem : emb c * a + w ∈ S_set := ⟨c, w, hw, rfl⟩
        simp only [coord, hmem, ↓reduceDIte]
        obtain ⟨w', hw', heq⟩ := hmem.choose_spec
        exact huniq _ _ _ _ hw' hw heq.symm
      have hcoord_bound (y₁ y₂ : w₀.localField) (hy₁ : y₁ ∈ S_set) (hy₂ : y₂ ∈ S_set) :
          Valued.v (emb (coord y₁ - coord y₂)) * Valued.v ϖ_w.val ^ N0 ≤ Valued.v (y₁ - y₂) := by
        obtain ⟨c₁, w₁, hw₁, rfl⟩ := hy₁
        obtain ⟨c₂, w₂, hw₂, rfl⟩ := hy₂
        rw [hcoord_eq c₁ w₁ hw₁, hcoord_eq c₂ w₂ hw₂]
        by_cases hc : c₁ = c₂
        · rw [hc, sub_self, emb.map_zero, Valued.v.map_zero, zero_mul]; exact zero_le
        · have hne : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hc
          have hfac : (emb c₁ * a + w₁) - (emb c₂ * a + w₂) =
              emb (c₁ - c₂) * (a + emb (c₁ - c₂)⁻¹ * (w₁ - w₂)) := by
            rw [mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul, map_sub]
            ring
          rw [hfac, map_mul]
          have hmem_W : emb (c₁ - c₂)⁻¹ * (w₁ - w₂) ∈ W_sub := by
            have hsm := W_sub.smul_mem (c₁ - c₂)⁻¹ (W_sub.sub_mem hw₁ hw₂)
            rwa [Algebra.smul_def] at hsm
          exact mul_le_mul_of_nonneg_left (hlb _ hmem_W).le zero_le
      have hne_nhds : (𝓝[S_set] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
      have hcauchy_c : Cauchy ((𝓝[S_set] z).map coord) := by
        refine ⟨hne_nhds.map coord, ?_⟩
        rw [(Valued.hasBasis_uniformity v.localField v.valSubring.ValueGroup).ge_iff]
        intro γv _
        obtain ⟨M, _, hM_lt⟩ := exists_unif_pow_lt_restrict hF v γv
        have hpos_w : 0 < Valued.v.restrict (R := w₀.localField) (ϖ_w.val ^ (e_ram * M + N0)) :=
          zero_lt_iff.mpr (by simp)
        let γw : (Valued.v (R := w₀.localField)).ValueGroup₀ˣ :=
          Units.mk0 (Valued.v.restrict (R := w₀.localField) (ϖ_w.val ^ (e_ram * M + N0))) hpos_w.ne'
        let U_z : Set w₀.localField :=
          {y : w₀.localField | Valued.v.restrict (R := w₀.localField) (y - z) < γw.val} ∩ S_set
        have hUz_mem : U_z ∈ 𝓝[S_set] z :=
          Filter.inter_mem (nhdsWithin_le_nhds (((isOpen_restrict_lt γw).preimage
            (continuous_id.sub continuous_const)).mem_nhds
            (by change Valued.v.restrict (R := w₀.localField) (z - z) < γw.val
                rw [sub_self, map_zero]; exact hpos_w))) self_mem_nhdsWithin
        have himg_mem : coord '' U_z ∈ (𝓝[S_set] z).map coord := Filter.image_mem_map hUz_mem
        refine Filter.mem_of_superset (Filter.prod_mem_prod himg_mem himg_mem) ?_
        rintro ⟨_, _⟩ ⟨⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, rfl⟩⟩
        change Valued.v.restrict (coord y₂ - coord y₁) < γv.val
        apply hM_lt
        rw [← hemb_val_pow]
        have hdiff_w : Valued.v (y₂ - y₁) ≤ Valued.v ϖ_w.val ^ (e_ram * M + N0) := by
          have h1 : y₂ - y₁ = (y₂ - z) - (y₁ - z) := by ring
          rw [h1, ← map_pow]
          have h1' : Valued.v (y₁ - z) < Valued.v (ϖ_w.val ^ (e_ram * M + N0)) :=
            (Valuation.restrict_lt_iff (v := Valued.v)).mp hy₁.1
          have h2' : Valued.v (y₂ - z) < Valued.v (ϖ_w.val ^ (e_ram * M + N0)) :=
            (Valuation.restrict_lt_iff (v := Valued.v)).mp hy₂.1
          exact ((Valued.v.map_sub _ _).trans_lt (max_lt h2' h1')).le
        have hbd := (hcoord_bound y₂ y₁ hy₂.2 hy₁.2).trans hdiff_w
        rw [pow_add] at hbd
        have hpos_N0 : 0 < Valued.v ϖ_w.val ^ N0 :=
          pow_pos (zero_lt_iff.mpr (val_uniformizerAt_ne_zero hE w₀)) N0
        exact le_of_mul_le_mul_right hbd hpos_N0
      obtain ⟨c₀, hc₀⟩ := CompleteSpace.complete hcauchy_c
      have hrem_tend : Tendsto (fun y : w₀.localField => y - emb (coord y) * a)
          (𝓝[S_set] z) (𝓝 (z - emb c₀ * a)) :=
        tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto z) |>.sub
          (((hemb_cont.tendsto c₀).comp hc₀).mul tendsto_const_nhds)
      have hrem_mem : ∀ᶠ y in 𝓝[S_set] z, y - emb (coord y) * a ∈ (W_sub : Set w₀.localField) := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        obtain ⟨c, w, hw, rfl⟩ := hy
        rw [hcoord_eq c w hw, add_sub_cancel_left]
        exact hw
      have hz_rem : z - emb c₀ * a ∈ W_sub := hW_cl.mem_of_tendsto hrem_tend hrem_mem
      exact ⟨c₀, z - emb c₀ * a, hz_rem, by ring⟩

set_option maxHeartbeats 600000 in
/-- When `TorD.dGal E V = ⊤` for a prime-degree Galois extension `E / F`,
`w₀.localField` is a degree-`q` Galois extension of `v.localField` whose norm
satisfies `ι_v (Algebra.norm v.localField y) = ∏ γ : Gal(E/F), ι_E γ y`. -/
theorem nonsplit_local_extension_norm (p q : ℕ) [hp : Fact p.Prime] (hq : Nat.Prime q)
    {F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    {k_F : Type} [Field k_F] [Algebra k_F F] [Algebra (RatFunc k_F) F]
    (hF : IsGlobalFunctionField k_F F)
    (E : IntermediateField F (BF F)) [FiniteDimensional F E] [IsGalois F E]
    (hdeg : Nat.card (E ≃ₐ[F] E) = q)
    {k_E : Type} [Field k_E] [Algebra k_E E] [Algebra (RatFunc k_E) E]
    (hE : IsGlobalFunctionField k_E E)
    (v : GlobalFunctionFieldPlace k_F F) (V : ValuationSubring (BF F))
    (hV : V.comap (algebraMap F (BF F)) = v.valSubring)
    (htop : TorD.dGal E V = ⊤)
    (ι_v : v.localField →+* Ev V)
    (hιv_cont : Continuous ι_v)
    (hιv_alg : ∀ x : F, ι_v (algebraMap F v.localField x) = incV V (algebraMap F (BF F) x))
    (hιv_int : ∀ z ∈ v.localIntegers, Valued.v (R := Ev V) (ι_v z) ≤ 1)
    (hιv_unit : ∀ u : v.localFieldˣ, Valued.v (R := Ev V) (ι_v u.val) = 1 ↔ u ∈ localUnits v)
    (ι_E : ∀ γ : E ≃ₐ[F] E, (placeAbove hE (placeEquiv hF v) V hV γ).localField →+* Ev V)
    (hιE_cont : ∀ γ, Continuous (ι_E γ))
    (hιE_alg : ∀ γ (x : E), ι_E γ (algebraMap E (placeAbove hE (placeEquiv hF v) V hV γ).localField x) =
      incV V (γ x : BF F))
    (hιE_int : ∀ γ, ∀ z ∈ (placeAbove hE (placeEquiv hF v) V hV γ).localIntegers,
      Valued.v (R := Ev V) (ι_E γ z) ≤ 1) :
    let w₀ := placeAbove hE (placeEquiv hF v) V hV 1
    ∃ (alg : Algebra v.localField w₀.localField),
      (∀ x : F, @algebraMap v.localField w₀.localField _ _ alg (algebraMap F v.localField x) =
        algebraMap E w₀.localField (algebraMap F E x)) ∧
      @FiniteDimensional v.localField w₀.localField _ _ alg.toModule ∧
      @Module.finrank v.localField w₀.localField _ _ alg.toModule = q ∧
      ∀ y : w₀.localField,
        ι_v (@Algebra.norm v.localField w₀.localField _ _ alg y) =
          ∏ γ : E ≃ₐ[F] E, ι_E γ (cast (congrArg (fun u : GlobalFunctionFieldPlace k_E E => u.localField)
            ((placeAbove_eq_one_iff p hE (placeEquiv hF v) V hV γ).mpr (htop ▸ Subgroup.mem_top γ)).symm) y) := by
  classical
  have : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p hp.out.ne_zero
  let pv := placeEquiv hF v
  let w₀ := placeAbove hE pv V hV 1
  have hcomap : w₀.valSubring.comap (algebraMap F E) = v.valSubring :=
    placeAbove_comap hE pv V hV 1
  have hw_eq (γ : E ≃ₐ[F] E) : placeAbove hE pv V hV γ = w₀ :=
    (placeAbove_eq_one_iff p hE pv V hV γ).mpr (htop ▸ Subgroup.mem_top γ)
  have hval_v_iff := (localEmbed_self_range_eq_base hF v V hV ι_v hιv_cont hιv_alg hιv_int hιv_unit).1
  obtain ⟨emb, hemb_cont, hemb_alg, hι1_emb⟩ :=
    localEmbed_of_placeAbove hF E hE v V hV ι_v hιv_cont hιv_alg (ι_E 1) (hιE_cont 1)
      (fun x => by simpa using hιE_alg 1 x)
  have hemb_int (x : v.localField) : Valued.v (emb x) ≤ 1 ↔ Valued.v x ≤ 1 := by
    constructor
    · intro hle
      have h1 : Valued.v (R := Ev V) (ι_v x) ≤ 1 := by
        rw [← hι1_emb x]; exact hιE_int 1 (emb x) hle
      have h2 := (hval_v_iff x 0).mp (by simpa using h1)
      simpa using h2
    · intro hle
      have hw0_cl : IsClosed (w₀.localIntegers : Set w₀.localField) :=
        AddSubgroup.isClosed_of_isOpen w₀.localIntegers.toAddSubgroup w₀.localIntegers_open
      have hcl_int : IsClosed {t : v.localField | emb t ∈ w₀.localIntegers} :=
        hw0_cl.preimage hemb_cont
      have hcl_sub : x ∈ closure (algebraMap F v.localField '' (v.valSubring : Set F)) := by
        rw [mem_closure_iff]
        intro U hU hmemU
        obtain ⟨_, ⟨hxU, hxO⟩, x₀, rfl⟩ :=
          mem_closure_iff.mp (v.algebraMap_denseRange x)
            (U ∩ (v.localIntegers : Set v.localField))
            (hU.inter v.localIntegers_open) ⟨hmemU, hle⟩
        exact ⟨algebraMap F v.localField x₀, hxU, x₀, (v.mem_localIntegers_iff x₀).mp hxO, rfl⟩
      refine closure_minimal ?_ hcl_int hcl_sub
      rintro _ ⟨t, ht, rfl⟩
      rw [Set.mem_ofPred_eq, hemb_alg]
      have ht_w : algebraMap F E t ∈ w₀.valSubring := by
        rw [← hcomap] at ht; exact ht
      exact (w₀.mem_localIntegers_iff _).mpr ht_w
  let ϖ_v := uniformizerAt hF v
  let ϖ_w := uniformizerAt hE w₀
  have hemb_ϖ_lt : Valued.v (emb ϖ_v.val) < 1 := by
    have hle : Valued.v (emb ϖ_v.val) ≤ 1 := (hemb_int ϖ_v.val).mpr (val_uniformizerAt_lt_one hF v).le
    have hne1 : Valued.v (emb ϖ_v.val) ≠ 1 := fun h1 => by
      have hinv_le : Valued.v (emb ϖ_v⁻¹.val) ≤ 1 := by
        rw [Units.val_inv_eq_inv_val, map_inv₀, map_inv₀, h1, inv_one]
      have hle_inv := (hemb_int ϖ_v⁻¹.val).mp hinv_le
      rw [Units.val_inv_eq_inv_val, map_inv₀,
        inv_le_one₀ (zero_lt_iff.mpr (val_uniformizerAt_ne_zero hF v))] at hle_inv
      exact not_lt_of_ge hle_inv (val_uniformizerAt_lt_one hF v)
    exact lt_of_le_of_ne hle hne1
  let e_ram : ℕ := (ordAt hE w₀ (Units.map emb.toMonoidHom ϖ_v)).toNat
  have he_ram_pos : 0 < e_ram := by
    have hpos : 0 < ordAt hE w₀ (Units.map emb.toMonoidHom ϖ_v) :=
      (ordAt_pos_iff hE w₀ _).mpr hemb_ϖ_lt
    omega
  have hemb_ϖ_val : Valued.v (emb ϖ_v.val) = Valued.v ϖ_w.val ^ e_ram := by
    have hpos : 0 < ordAt hE w₀ (Units.map emb.toMonoidHom ϖ_v) :=
      (ordAt_pos_iff hE w₀ _).mpr hemb_ϖ_lt
    have h1 := val_eq_zpow_ordAt hE w₀ (Units.map emb.toMonoidHom ϖ_v)
    change Valued.v (emb ϖ_v.val) = Valued.v ϖ_w.val ^ ordAt hE w₀ (Units.map emb.toMonoidHom ϖ_v) at h1
    rw [h1, ← Int.toNat_of_nonneg hpos.le, zpow_natCast]
  have hemb_val_pow (x : v.localField) (M : ℕ) :
      Valued.v (emb x) ≤ Valued.v ϖ_w.val ^ (e_ram * M) ↔ Valued.v x ≤ Valued.v ϖ_v.val ^ M := by
    have h1 : Valued.v (emb (x / ϖ_v.val ^ M)) ≤ 1 ↔ Valued.v (x / ϖ_v.val ^ M) ≤ 1 :=
      hemb_int (x / ϖ_v.val ^ M)
    rw [map_div₀, map_pow, map_div₀, map_pow, hemb_ϖ_val, ← pow_mul,
      val_div_le_iff (pow_ne_zero _ (val_uniformizerAt_ne_zero hE w₀)), one_mul,
      map_div₀, map_pow, val_div_le_iff (pow_ne_zero _ (val_uniformizerAt_ne_zero hF v)), one_mul] at h1
    exact h1
  let alg : Algebra v.localField w₀.localField := emb.toAlgebra
  have hγ_pres (γ : E ≃ₐ[F] E) (x : E) : γ x ∈ w₀.valSubring ↔ x ∈ w₀.valSubring := by
    have h1 := hw_eq γ
    change x ∈ (placeAbove hE pv V hV γ).valSubring ↔ x ∈ w₀.valSubring
    rw [h1]
  have hγ_cont_hom (γ : E ≃ₐ[F] E) :
      ∃ φ : w₀.localField →+* w₀.localField, Continuous φ ∧
        ∀ x : E, φ (algebraMap E w₀.localField x) = algebraMap E w₀.localField (γ x) := by
    let jw := WithVal.equiv w₀.valSubring.valuation
    let fγ : WithVal w₀.valSubring.valuation →+* w₀.localField :=
      (algebraMap E w₀.localField).comp (γ.toRingHom.comp jw.toRingHom)
    have hcf : Continuous fγ := by
      apply continuous_of_continuousAt_zero
      rw [ContinuousAt, map_zero,
        (Valued.hasBasis_nhds_zero w₀.localField w₀.valSubring.ValueGroup).tendsto_right_iff]
      intro g_val _
      obtain ⟨N, _, hN_lt⟩ := exists_unif_pow_lt_restrict hE w₀ g_val
      have hw_dvr : IsDiscreteValuationRing w₀.valSubring := LB4Liuxiv.isDiscreteValuationRing w₀ hE
      obtain ⟨πw, hπw⟩ := IsDiscreteValuationRing.exists_irreducible w₀.valSubring
      have hπw0 : (πw : E) ≠ 0 := fun e => hπw.ne_zero (Subtype.ext e)
      have hγπ_lt : Valued.v (algebraMap E w₀.localField (γ πw.val)) < 1 := by
        rw [w₀.valuation_algebraMap]
        have hinv_not : (γ πw.val)⁻¹ ∉ w₀.valSubring := by
          intro hm
          rw [← map_inv₀, hγ_pres] at hm
          apply hπw.not_isUnit
          exact isUnit_of_dvd_one ⟨⟨πw.val⁻¹, hm⟩, Subtype.ext (mul_inv_cancel₀ hπw0).symm⟩
        exact w₀.valSubring.mem_nonunits_iff.mp (w₀.valSubring.mem_nonunits_iff_or.mpr (Or.inr hinv_not))
      have hγπ_le : Valued.v (algebraMap E w₀.localField (γ πw.val)) ≤ Valued.v ϖ_w.val :=
        (val_lt_one_iff_le_unif hE w₀ _).mp hγπ_lt
      let a : E := πw.val ^ N
      have ha0 : a ≠ 0 := pow_ne_zero N hπw0
      have he : ∀ᶠ x : WithVal w₀.valSubring.valuation in 𝓝 0,
          x / jw.symm a ∈ Valued.v.valuationSubring := by
        have ct : Continuous (fun x : WithVal w₀.valSubring.valuation => x / jw.symm a) :=
          continuous_id.div_const _
        apply (ct.tendsto 0).eventually
        apply (Valued.isOpen_valuationSubring _).eventually_mem
        simp only [zero_div]
        exact zero_mem _
      filter_upwards [he] with x hx
      apply hN_lt
      have hmem : jw x / a ∈ w₀.valSubring := by
        have h' : w₀.valSubring.valuation (jw (x / jw.symm a)) ≤ 1 := hx
        rw [map_div₀, RingEquiv.apply_symm_apply, w₀.valSubring.valuation_le_one_iff] at h'
        exact h'
      have hmemγ : γ (jw x / a) ∈ w₀.valSubring := (hγ_pres γ _).mpr hmem
      have hle1 : Valued.v (algebraMap E w₀.localField (γ (jw x / a))) ≤ 1 := by
        rw [w₀.valuation_algebraMap]; exact (w₀.valSubring.valuation_le_one_iff _).mpr hmemγ
      have hmul : fγ x = (algebraMap E w₀.localField (γ πw.val)) ^ N *
          algebraMap E w₀.localField (γ (jw x / a)) := by
        change algebraMap E w₀.localField (γ (jw x)) = _
        rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, mul_div_cancel₀ _ ha0]
      rw [hmul, map_mul, map_pow]
      exact (mul_le_of_le_one_right zero_le hle1).trans (pow_le_pow_left' hγπ_le N)
    exact ⟨UniformSpace.Completion.extensionHom fγ hcf,
      UniformSpace.Completion.continuous_extension,
      fun x => UniformSpace.Completion.extensionHom_coe fγ hcf (jw.symm x)⟩
  choose φ_loc hφ_cont hφ_alg using hγ_cont_hom
  have hφ_comp (γ₁ γ₂ : E ≃ₐ[F] E) (y : w₀.localField) :
      φ_loc γ₁ (φ_loc γ₂ y) = φ_loc (γ₁ * γ₂) y := by
    have hclosed : IsClosed {z : w₀.localField | φ_loc γ₁ (φ_loc γ₂ z) = φ_loc (γ₁ * γ₂) z} :=
      isClosed_eq ((hφ_cont γ₁).comp (hφ_cont γ₂)) (hφ_cont (γ₁ * γ₂))
    refine closure_minimal ?_ hclosed (w₀.algebraMap_denseRange y)
    rintro _ ⟨x, rfl⟩
    simp only [Set.mem_ofPred_eq, hφ_alg, AlgEquiv.mul_apply]
  have hφ_one (y : w₀.localField) : φ_loc 1 y = y := by
    have hclosed : IsClosed {z : w₀.localField | φ_loc 1 z = z} :=
      isClosed_eq (hφ_cont 1) continuous_id
    refine closure_minimal ?_ hclosed (w₀.algebraMap_denseRange y)
    rintro _ ⟨x, rfl⟩; simp [hφ_alg]
  have hφ_comm (γ : E ≃ₐ[F] E) (t : v.localField) : φ_loc γ (emb t) = emb t := by
    have hclosed : IsClosed {z : v.localField | φ_loc γ (emb z) = emb z} :=
      isClosed_eq ((hφ_cont γ).comp hemb_cont) hemb_cont
    refine closure_minimal ?_ hclosed (v.algebraMap_denseRange t)
    rintro _ ⟨x, rfl⟩
    rw [Set.mem_ofPred_eq, hemb_alg]
    change φ_loc γ (algebraMap E w₀.localField (algebraMap F E x)) =
      algebraMap E w₀.localField (algebraMap F E x)
    rw [hφ_alg, γ.commutes]
  have hι1_φ (γ : E ≃ₐ[F] E) (y : w₀.localField) :
      ι_E 1 (φ_loc γ y) =
        ι_E γ (cast (congrArg (fun u : GlobalFunctionFieldPlace k_E E => u.localField) (hw_eq γ).symm) y) := by
    have hcast_cont : Continuous (fun z : w₀.localField =>
        ι_E γ (cast (congrArg (fun u : GlobalFunctionFieldPlace k_E E => u.localField) (hw_eq γ).symm) z)) :=
      cast_localField_cont (hw_eq γ) (ι_E γ) (hιE_cont γ)
    have hcl : IsClosed {z : w₀.localField | ι_E 1 (φ_loc γ z) =
        ι_E γ (cast (congrArg (fun u : GlobalFunctionFieldPlace k_E E => u.localField) (hw_eq γ).symm) z)} :=
      isClosed_eq ((hιE_cont 1).comp (hφ_cont γ)) hcast_cont
    refine closure_minimal ?_ hcl (w₀.algebraMap_denseRange y)
    rintro _ ⟨x, rfl⟩
    rw [Set.mem_ofPred_eq, hφ_alg γ x, hιE_alg 1 (γ x), AlgEquiv.one_apply,
      cast_localField_alg (hw_eq γ) x, hιE_alg γ x]
  let _ : Algebra v.localField w₀.localField := alg
  let γEquiv (γ : E ≃ₐ[F] E) : w₀.localField ≃ₐ[v.localField] w₀.localField :=
    { toFun := φ_loc γ
      invFun := φ_loc γ⁻¹
      left_inv := fun y => by rw [hφ_comp, inv_mul_cancel, hφ_one]
      right_inv := fun y => by rw [hφ_comp, mul_inv_cancel, hφ_one]
      map_mul' := (φ_loc γ).map_mul
      map_add' := (φ_loc γ).map_add
      commutes' := hφ_comm γ }
  have hγEquiv_inj : Function.Injective γEquiv := by
    intro γ₁ γ₂ heq
    apply AlgEquiv.ext
    intro x
    have h1 := congrArg (fun f => f (algebraMap E w₀.localField x)) heq
    change φ_loc γ₁ (algebraMap E w₀.localField x) = φ_loc γ₂ (algebraMap E w₀.localField x) at h1
    rw [hφ_alg, hφ_alg] at h1
    exact (algebraMap E w₀.localField).injective h1
  have hclosed_span : ∀ (m : ℕ) (g : Fin m → w₀.localField),
      IsClosed (Submodule.span v.localField (Set.range g) : Set w₀.localField) :=
    isClosed_span_of_localEmbed hF hE v w₀ emb hemb_cont e_ram hemb_val_pow
  let b := Module.Basis.ofVectorSpace F E
  have hcard_b : Nat.card (Module.Basis.ofVectorSpaceIndex F E) = q := by
    rw [← Module.finrank_eq_nat_card_basis b, ← IsGalois.card_aut_eq_finrank F E, hdeg]
  have hfin_idx : Finite (Module.Basis.ofVectorSpaceIndex F E) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_b]; exact hq.ne_zero)
  let eqv_idx : Fin q ≃ Module.Basis.ofVectorSpaceIndex F E :=
    (Finite.equivFinOfCardEq hcard_b).symm
  let g_span : Fin q → w₀.localField := fun i => algebraMap E w₀.localField (b (eqv_idx i))
  let S : Submodule v.localField w₀.localField := Submodule.span v.localField (Set.range g_span)
  have hS_closed : IsClosed (S : Set w₀.localField) := hclosed_span q g_span
  have hS_top : S = ⊤ := by
    have hE_sub : Set.range (algebraMap E w₀.localField) ⊆ (S : Set w₀.localField) := by
      rintro _ ⟨x, rfl⟩
      have hx_rep := (b.sum_repr x).symm
      rw [hx_rep, map_sum]
      refine S.sum_mem fun i _ => ?_
      rw [Algebra.smul_def, map_mul, ← hemb_alg]
      exact S.smul_mem (algebraMap F v.localField (b.repr x i))
        (Submodule.subset_span ⟨eqv_idx.symm i, by simp [g_span]⟩)
    ext y
    simp only [Submodule.mem_top, iff_true]
    exact closure_minimal hE_sub hS_closed (w₀.algebraMap_denseRange y)
  have hfd_loc : FiniteDimensional v.localField w₀.localField := by
    have hS_fd : FiniteDimensional v.localField S :=
      FiniteDimensional.span_of_finite v.localField (Set.finite_range g_span)
    exact Module.Finite.equiv (LinearEquiv.ofTop S hS_top)
  have hrank_le : Module.finrank v.localField w₀.localField ≤ q := by
    have h1 := finrank_span_le_card (R := v.localField) (Set.range g_span)
    rw [show Submodule.span v.localField (Set.range g_span) = ⊤ from hS_top, finrank_top] at h1
    have h2 : (Set.range g_span).toFinset.card ≤ q := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    exact h1.trans h2
  -- Bijection `(w₀.localField ≃ₐ[v.localField] w₀.localField) ≃ (w₀.localField →ₐ[v.localField] w₀.localField)`!
  have hhom_bij : Function.Bijective (fun α : w₀.localField ≃ₐ[v.localField] w₀.localField =>
      (α : w₀.localField →ₐ[v.localField] w₀.localField)) := by
    refine ⟨fun _ _ h => AlgEquiv.ext fun x => congrArg (fun f => f x) h, fun f => ?_⟩
    have hlin_bij : Function.Bijective f.toLinearMap :=
      ⟨f.injective, LinearMap.injective_iff_surjective.mp f.injective⟩
    exact ⟨AlgEquiv.ofBijective f hlin_bij, AlgHom.ext fun _ => rfl⟩
  have hcard_aut_le : Nat.card (w₀.localField ≃ₐ[v.localField] w₀.localField) ≤
      Module.finrank v.localField w₀.localField := by
    rw [Nat.card_congr (Equiv.ofBijective _ hhom_bij)]
    exact card_algHom_le_finrank v.localField w₀.localField w₀.localField
  have hfin_aut : Finite (w₀.localField ≃ₐ[v.localField] w₀.localField) := inferInstance
  have hq_le_aut : q ≤ Nat.card (w₀.localField ≃ₐ[v.localField] w₀.localField) := by
    rw [← hdeg]
    exact Nat.card_le_card_of_injective γEquiv hγEquiv_inj
  have hrank_eq : Module.finrank v.localField w₀.localField = q :=
    le_antisymm hrank_le (hq_le_aut.trans hcard_aut_le)
  have hcard_aut_eq : Nat.card (w₀.localField ≃ₐ[v.localField] w₀.localField) = q :=
    le_antisymm (hcard_aut_le.trans hrank_le) hq_le_aut
  have hγEquiv_bij : Function.Bijective γEquiv := by
    have hcard_eq : Fintype.card (E ≃ₐ[F] E) = Fintype.card (w₀.localField ≃ₐ[v.localField] w₀.localField) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hdeg, hcard_aut_eq]
    exact (Fintype.bijective_iff_injective_and_card γEquiv).mpr ⟨hγEquiv_inj, hcard_eq⟩
  have hgal_loc : IsGalois v.localField w₀.localField :=
    IsGalois.of_card_aut_eq_finrank v.localField w₀.localField (hcard_aut_eq.trans hrank_eq.symm)
  refine ⟨alg, hemb_alg, hfd_loc, hrank_eq, fun y => ?_⟩
  have hnorm_prod : emb (Algebra.norm v.localField y) =
      ∏ σ : w₀.localField ≃ₐ[v.localField] w₀.localField, σ y :=
    Algebra.norm_eq_prod_automorphisms v.localField y
  have hnorm_γ : emb (Algebra.norm v.localField y) = ∏ γ : E ≃ₐ[F] E, φ_loc γ y := by
    rw [hnorm_prod]
    exact (Fintype.prod_bijective γEquiv hγEquiv_bij _ _ fun γ => rfl).symm
  rw [← hι1_emb, hnorm_γ, map_prod]
  refine Finset.prod_congr rfl fun γ _ => hι1_φ γ y

set_option maxHeartbeats 600000 in
/-- When `E / F` is unramified at `v`, every place `w_γ = placeAbove hE pv V hV γ`
satisfies `Valued.v (ι_E γ ϖ_{w_γ}) = Valued.v (ι_v ϖ_v)`. -/
theorem unramified_uniformizer_val_eq (p : ℕ) [hp : Fact p.Prime]
    {F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    {k_F : Type} [Field k_F] [Algebra k_F F] [Algebra (RatFunc k_F) F]
    (hF : IsGlobalFunctionField k_F F)
    (E : IntermediateField F (BF F)) [FiniteDimensional F E] [IsGalois F E]
    {k_E : Type} [Field k_E] [Algebra k_E E] [Algebra (RatFunc k_E) E]
    (hE : IsGlobalFunctionField k_E E)
    (v : GlobalFunctionFieldPlace k_F F) (V : ValuationSubring (BF F))
    (hV : V.comap (algebraMap F (BF F)) = v.valSubring)
    (hinert : ∀ s ∈ V.inertiaSubgroup F, s.val ∈ E.fixingSubgroup)
    (ι_v : v.localField →+* Ev V)
    (hιv_alg : ∀ x : F, ι_v (algebraMap F v.localField x) = incV V (algebraMap F (BF F) x))
    (hιv_unit : ∀ u : v.localFieldˣ, Valued.v (R := Ev V) (ι_v u.val) = 1 ↔ u ∈ localUnits v)
    (ι_E : ∀ γ : E ≃ₐ[F] E, (placeAbove hE (placeEquiv hF v) V hV γ).localField →+* Ev V)
    (hιE_alg : ∀ γ (x : E), ι_E γ (algebraMap E (placeAbove hE (placeEquiv hF v) V hV γ).localField x) =
      incV V (γ x : BF F))
    (hιE_unit : ∀ γ (u : (placeAbove hE (placeEquiv hF v) V hV γ).localFieldˣ),
      u ∈ localUnits _ → Valued.v (R := Ev V) (ι_E γ u.val) = 1)
    (γ : E ≃ₐ[F] E) :
    Valued.v (R := Ev V) (ι_E γ (uniformizerAt hE (placeAbove hE (placeEquiv hF v) V hV γ)).val) =
      Valued.v (R := Ev V) (ι_v (uniformizerAt hF v).val) := by
  classical
  let pv := placeEquiv hF v
  let wPlace (δ : E ≃ₐ[F] E) : GlobalFunctionFieldPlace k_E E := placeAbove hE pv V hV δ
  have hcomap1 : (wPlace 1).valSubring.comap (algebraMap F E) = v.valSubring :=
    placeAbove_comap hE pv V hV 1
  obtain ⟨gD, hgD⟩ : ∃ g : V.decompositionSubgroup F,
      ∀ x : V, V.valuation ((g⁻¹).val x.val - x.val ^ Nat.card (IsLocalRing.ResidueField pv.val)) < 1 := by
    have hcheb := Conjectures.LanglandsBridges.V4FunctionFieldGeometricChebotarev (ZMod p) F
    obtain ⟨_, _, _, _, hlift, _⟩ := hcheb.1 pv
    obtain ⟨s, hs_stab, hs_frob⟩ := hlift V hV
    have hs_dec : s ∈ V.decompositionSubgroup F :=
      TorD.preservesVal fun x hx => (hs_stab x).mpr hx
    refine ⟨⟨s, hs_dec⟩, fun x => ?_⟩
    have h1 := hs_frob (s.symm x.val) (by
      have h2 := hs_stab (s.symm x.val); rw [AlgEquiv.apply_symm_apply] at h2; exact h2.mp x.property)
    rw [AlgEquiv.apply_symm_apply] at h1
    change V.valuation (s.symm x.val - x.val ^ Nat.card (IsLocalRing.ResidueField pv.val)) < 1
    rw [← Valuation.map_neg, neg_sub]; exact h1
  obtain ⟨⟨π, hπ0, _, hπ_ord_w0⟩, _, _⟩ :=
    unramified_decomp_info p hE pv V hV hinert gD hgD
  let π_v : v.localFieldˣ := Units.map (algebraMap F v.localField).toMonoidHom (Units.mk0 π.val hπ0)
  have hπ_ord_v : ordAt hF v π_v = 1 := by
    have hpos : 0 < ordAt hF v π_v := by
      rw [ordAt_pos_iff]
      change Valued.v (algebraMap F v.localField π.val) < 1
      rw [v.valuation_algebraMap]
      have hlt_w0 : Valued.v (algebraMap E (wPlace 1).localField (algebraMap F E π.val)) < 1 :=
        (ordAt_pos_iff hE (wPlace 1)
          (Units.map (algebraMap E (wPlace 1).localField).toMonoidHom
            (Units.map (algebraMap F E).toMonoidHom (Units.mk0 π.val hπ0)))).mp
          (by rw [hπ_ord_w0]; exact zero_lt_one)
      rw [(wPlace 1).valuation_algebraMap] at hlt_w0
      have hinv_not : π.val⁻¹ ∉ v.valSubring := by
        intro hm
        have h1 : (algebraMap F E π.val)⁻¹ ∈ (wPlace 1).valSubring := by
          rw [← map_inv₀]; exact (SetLike.ext_iff.mp hcomap1 π.val⁻¹).mpr hm
        have hle := ((wPlace 1).valSubring.valuation_le_one_iff _).mpr h1
        rw [map_inv₀, inv_le_one₀ (by simp [pos_iff_ne_zero, hπ0])] at hle
        exact not_lt_of_ge hle hlt_w0
      exact v.valSubring.mem_nonunits_iff.mp (v.valSubring.mem_nonunits_iff_or.mpr (Or.inr hinv_not))
    have hle1 : ordAt hF v π_v ≤ 1 := by
      obtain ⟨y, hy⟩ : ∃ y : F, Valued.v (algebraMap F v.localField y - (uniformizerAt hF v).val) <
          Valued.v (uniformizerAt hF v).val := by
        have hpos' : 0 < Valued.v.restrict (uniformizerAt hF v).val :=
          zero_lt_iff.mpr (by simp [(uniformizerAt hF v).ne_zero])
        let γ0 : (Valued.v (R := v.localField)).ValueGroup₀ˣ :=
          Units.mk0 (Valued.v.restrict (uniformizerAt hF v).val) hpos'.ne'
        have hopen : IsOpen {z : v.localField | Valued.v.restrict (z - (uniformizerAt hF v).val) < γ0.val} :=
          (isOpen_restrict_lt γ0).preimage (continuous_id.sub continuous_const)
        obtain ⟨_, hmem, y, rfl⟩ := mem_closure_iff.mp (v.algebraMap_denseRange (uniformizerAt hF v).val)
          _ hopen (by change Valued.v.restrict ((uniformizerAt hF v).val - (uniformizerAt hF v).val) < γ0.val
                      rw [sub_self, map_zero]; exact hpos')
        exact ⟨y, (Valuation.restrict_lt_iff (v := Valued.v)).mp hmem⟩
      have hy_eq : Valued.v (algebraMap F v.localField y) = Valued.v (uniformizerAt hF v).val := by
        have h1 : algebraMap F v.localField y =
            (algebraMap F v.localField y - (uniformizerAt hF v).val) + (uniformizerAt hF v).val := by ring
        rw [h1, Valued.v.map_add_eq_of_lt_right hy]
      have hy0 : y ≠ 0 := fun h0 => (uniformizerAt hF v).ne_zero (by
        have := hy_eq; rw [h0, map_zero, map_zero] at this
        exact (Valuation.zero_iff Valued.v).mp this.symm)
      let y_u : v.localFieldˣ := Units.map (algebraMap F v.localField).toMonoidHom (Units.mk0 y hy0)
      have hy_ord_v : ordAt hF v y_u = 1 := by
        have h1 := val_eq_zpow_ordAt hF v y_u
        change Valued.v (algebraMap F v.localField y) = _ at h1
        rw [hy_eq] at h1
        conv_lhs at h1 => rw [← zpow_one (Valued.v (uniformizerAt hF v).val)]
        exact ((zpow_right_strictAnti₀ (zero_lt_iff.mpr (val_uniformizerAt_ne_zero hF v))
          (val_uniformizerAt_lt_one hF v)).injective h1).symm
      let y_w0 : (wPlace 1).localFieldˣ :=
        Units.map (algebraMap E (wPlace 1).localField).toMonoidHom
          (Units.map (algebraMap F E).toMonoidHom (Units.mk0 y hy0))
      have hy_ord_w0 : 0 < ordAt hE (wPlace 1) y_w0 := by
        rw [ordAt_pos_iff]
        change Valued.v (algebraMap E (wPlace 1).localField (algebraMap F E y)) < 1
        rw [(wPlace 1).valuation_algebraMap]
        have hy_lt_v : v.valSubring.valuation y < 1 := by
          rw [← v.valuation_algebraMap, hy_eq]; exact val_uniformizerAt_lt_one hF v
        have hinv_not : (algebraMap F E y)⁻¹ ∉ (wPlace 1).valSubring := by
          intro hm
          have h1 : y⁻¹ ∈ (wPlace 1).valSubring.comap (algebraMap F E) := by
            change algebraMap F E y⁻¹ ∈ (wPlace 1).valSubring; rwa [map_inv₀]
          rw [hcomap1] at h1
          have hle := (v.valSubring.valuation_le_one_iff _).mpr h1
          rw [map_inv₀, inv_le_one₀ (by simp [pos_iff_ne_zero, hy0])] at hle
          exact not_lt_of_ge hle hy_lt_v
        exact (wPlace 1).valSubring.mem_nonunits_iff.mp
          ((wPlace 1).valSubring.mem_nonunits_iff_or.mpr (Or.inr hinv_not))
      have hquot_w0 : algebraMap F E (y / π.val) ∈ (wPlace 1).valSubring := by
        rw [← (wPlace 1).mem_localIntegers_iff]
        have hord_q : 0 ≤ ordAt hE (wPlace 1) (y_w0 *
            (Units.map (algebraMap E (wPlace 1).localField).toMonoidHom
              (Units.map (algebraMap F E).toMonoidHom (Units.mk0 π.val hπ0)))⁻¹) := by
          rw [ordAt_mul, ordAt_inv_eq hE (wPlace 1), hπ_ord_w0]; omega
        have h1 := val_eq_zpow_ordAt hE (wPlace 1) (y_w0 *
            (Units.map (algebraMap E (wPlace 1).localField).toMonoidHom
              (Units.map (algebraMap F E).toMonoidHom (Units.mk0 π.val hπ0)))⁻¹)
        have hval_le : Valued.v (y_w0 *
            (Units.map (algebraMap E (wPlace 1).localField).toMonoidHom
              (Units.map (algebraMap F E).toMonoidHom (Units.mk0 π.val hπ0)))⁻¹).val ≤ 1 := by
          rw [h1]
          obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hord_q
          rw [hm, zpow_natCast]
          exact pow_le_one₀ zero_le (val_uniformizerAt_lt_one hE (wPlace 1)).le
        change Valued.v (algebraMap E (wPlace 1).localField (algebraMap F E (y / π.val))) ≤ 1
        simpa [y_w0, div_eq_mul_inv, map_mul, map_inv₀] using hval_le
      have hquot_v : y / π.val ∈ v.valSubring :=
        (SetLike.ext_iff.mp hcomap1 (y / π.val)).mp hquot_w0
      have hord_qv : 0 ≤ ordAt hF v (y_u * π_v⁻¹) := by
        have hval_le : Valued.v (y_u * π_v⁻¹).val ≤ 1 := by
          have h1 : (y_u * π_v⁻¹).val = algebraMap F v.localField (y / π.val) := by
            simp [y_u, π_v, div_eq_mul_inv, map_mul, map_inv₀]
          rw [h1, v.valuation_algebraMap]
          exact (v.valSubring.valuation_le_one_iff _).mpr hquot_v
        rw [val_eq_zpow_ordAt hF v] at hval_le
        conv_rhs at hval_le => rw [← zpow_zero (Valued.v (uniformizerAt hF v).val)]
        exact (zpow_right_strictAnti₀ (zero_lt_iff.mpr (val_uniformizerAt_ne_zero hF v))
          (val_uniformizerAt_lt_one hF v)).le_iff_ge.mp hval_le
      rw [ordAt_mul, ordAt_inv_eq hF v, hy_ord_v] at hord_qv
      omega
    omega
  have hπ_val_V : Valued.v (R := Ev V) (incV V (algebraMap F (BF F) π.val)) =
      Valued.v (R := Ev V) (ι_v (uniformizerAt hF v).val) := by
    rw [← hιv_alg π.val]
    have hrat : π_v * (uniformizerAt hF v)⁻¹ ∈ localUnits v := by
      rw [← ordAt_eq_zero_iff hF v, ordAt_mul, ordAt_inv_eq hF v, hπ_ord_v, ordAt_uniformizerAt, add_neg_cancel]
    have h1 := (hιv_unit _).mpr hrat
    rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, map_mul, map_inv₀] at h1
    exact eq_of_mul_inv_eq_one h1
  let π_wγ : (wPlace γ).localFieldˣ :=
    Units.map (algebraMap E (wPlace γ).localField).toMonoidHom
      (Units.map (algebraMap F E).toMonoidHom (Units.mk0 π.val hπ0))
  have hord_wγ : ordAt hE (wPlace γ) π_wγ = 1 := by
    let hγ_ring : (wPlace γ).valSubring ≃+* (wPlace 1).valSubring :=
      { toFun := fun x => ⟨γ x.val, x.property⟩
        invFun := fun x => ⟨γ.symm x.val, by
          change (γ (γ.symm x.val) : BF F) ∈ V; rw [γ.apply_symm_apply]; exact x.property⟩
        left_inv := fun x => Subtype.ext (γ.symm_apply_apply x.val)
        right_inv := fun x => Subtype.ext (γ.apply_symm_apply x.val)
        map_mul' := fun x y => Subtype.ext (map_mul γ x.val y.val)
        map_add' := fun x y => Subtype.ext (map_add γ x.val y.val) }
    have hπ_mem_w0 : algebraMap F E π.val ∈ (wPlace 1).valSubring := by
      have hlt := (ordAt_pos_iff hE (wPlace 1)
        (Units.map (algebraMap E (wPlace 1).localField).toMonoidHom
          (Units.map (algebraMap F E).toMonoidHom (Units.mk0 π.val hπ0)))).mp
        (by rw [hπ_ord_w0]; exact zero_lt_one)
      change Valued.v (algebraMap E (wPlace 1).localField (algebraMap F E π.val)) < 1 at hlt
      rw [(wPlace 1).valuation_algebraMap] at hlt
      exact ((wPlace 1).valSubring.valuation_le_one_iff _).mp hlt.le
    have hπ_irr_w0 : Irreducible (⟨algebraMap F E π.val, hπ_mem_w0⟩ : (wPlace 1).valSubring) := by
      have : IsDiscreteValuationRing (wPlace 1).valSubring := LB4Liuxiv.isDiscreteValuationRing _ hE
      obtain ⟨q0, hq0⟩ := IsDiscreteValuationRing.exists_irreducible (wPlace 1).valSubring
      have hq0_ne : q0.val ≠ 0 := fun e => hq0.ne_zero (Subtype.ext e)
      let q0_u : (wPlace 1).localFieldˣ :=
        Units.map (algebraMap E (wPlace 1).localField).toMonoidHom (Units.mk0 q0.val hq0_ne)
      have hq0_pos : 0 < ordAt hE (wPlace 1) q0_u := by
        rw [ordAt_pos_iff]
        change Valued.v (algebraMap E (wPlace 1).localField q0.val) < 1
        rw [(wPlace 1).valuation_algebraMap]
        exact ((wPlace 1).valSubring.valuation_lt_one_iff q0).mp hq0.not_isUnit
      have hπ_mem_max : (⟨algebraMap F E π.val, hπ_mem_w0⟩ : (wPlace 1).valSubring) ∈
          IsLocalRing.maximalIdeal (wPlace 1).valSubring := by
        rw [(wPlace 1).valSubring.valuation_lt_one_iff]
        have hlt := (ordAt_pos_iff hE (wPlace 1)
          (Units.map (algebraMap E (wPlace 1).localField).toMonoidHom
            (Units.map (algebraMap F E).toMonoidHom (Units.mk0 π.val hπ0)))).mp
          (by rw [hπ_ord_w0]; exact zero_lt_one)
        change Valued.v (algebraMap E (wPlace 1).localField (algebraMap F E π.val)) < 1 at hlt
        rwa [(wPlace 1).valuation_algebraMap] at hlt
      rw [hq0.maximalIdeal_eq, Ideal.mem_span_singleton] at hπ_mem_max
      obtain ⟨c, hc⟩ := hπ_mem_max
      have hc_unit : IsUnit c := by
        have hπ_eq_qc : algebraMap F E π.val = q0.val * c.val := congrArg Subtype.val hc
        have hc0 : c.val ≠ 0 := fun e => hπ0 ((algebraMap F E).injective (by rw [hπ_eq_qc, e, mul_zero, map_zero]))
        let c_u : (wPlace 1).localFieldˣ :=
          Units.map (algebraMap E (wPlace 1).localField).toMonoidHom (Units.mk0 c.val hc0)
        have hord_c : ordAt hE (wPlace 1) c_u = 0 := by
          have hprod : Units.map (algebraMap E (wPlace 1).localField).toMonoidHom
              (Units.map (algebraMap F E).toMonoidHom (Units.mk0 π.val hπ0)) = q0_u * c_u :=
            Units.ext (by simp [q0_u, c_u, ← map_mul, hπ_eq_qc])
          have hsum : ordAt hE (wPlace 1) (Units.map (algebraMap E (wPlace 1).localField).toMonoidHom
              (Units.map (algebraMap F E).toMonoidHom (Units.mk0 π.val hπ0))) = 1 := hπ_ord_w0
          rw [hprod, ordAt_mul] at hsum
          have hc_nn : 0 ≤ ordAt hE (wPlace 1) c_u := by
            have hle : Valued.v c_u.val ≤ 1 := by
              change Valued.v (algebraMap E (wPlace 1).localField c.val) ≤ 1
              rw [(wPlace 1).valuation_algebraMap]
              exact ((wPlace 1).valSubring.valuation_le_one_iff _).mpr c.property
            rw [val_eq_zpow_ordAt hE (wPlace 1)] at hle
            conv_rhs at hle => rw [← zpow_zero (Valued.v (uniformizerAt hE (wPlace 1)).val)]
            exact (zpow_right_strictAnti₀ (zero_lt_iff.mpr (val_uniformizerAt_ne_zero hE (wPlace 1)))
              (val_uniformizerAt_lt_one hE (wPlace 1))).le_iff_ge.mp hle
          omega
        have hc_val1 : (wPlace 1).valSubring.valuation c.val = 1 := by
          rw [← (wPlace 1).valuation_algebraMap]
          exact (mem_localUnits_iff_val hE (wPlace 1) c_u).mp ((ordAt_eq_zero_iff hE (wPlace 1) c_u).mp hord_c)
        exact ((wPlace 1).valSubring.valuation_eq_one_iff c).mpr hc_val1
      rw [hc]
      exact (Associated.irreducible ⟨hc_unit.unit, rfl⟩ hq0)
    have hπ_mem_wγ : algebraMap F E π.val ∈ (wPlace γ).valSubring := by
      change (γ (algebraMap F E π.val) : BF F) ∈ V
      rw [γ.commutes]
      exact hπ_mem_w0
    have hπ_irr_wγ : Irreducible (⟨algebraMap F E π.val, hπ_mem_wγ⟩ : (wPlace γ).valSubring) := by
      have heq_img : hγ_ring ⟨algebraMap F E π.val, hπ_mem_wγ⟩ = ⟨algebraMap F E π.val, hπ_mem_w0⟩ :=
        Subtype.ext (by change γ (algebraMap F E π.val) = algebraMap F E π.val; exact γ.commutes π.val)
      have h_irr : Irreducible (hγ_ring ⟨algebraMap F E π.val, hπ_mem_wγ⟩) := heq_img.symm ▸ hπ_irr_w0
      exact ⟨fun hu => h_irr.not_isUnit (hu.map hγ_ring.toRingHom),
        fun a b hab => by
          have hab' := congrArg hγ_ring hab
          rw [map_mul] at hab'
          rcases h_irr.isUnit_or_isUnit hab' with ha | hb
          · left; have h' : IsUnit (hγ_ring.symm (hγ_ring a)) := ha.map hγ_ring.symm.toRingHom; rwa [RingEquiv.symm_apply_apply] at h'
          · right; have h' : IsUnit (hγ_ring.symm (hγ_ring b)) := hb.map hγ_ring.symm.toRingHom; rwa [RingEquiv.symm_apply_apply] at h'⟩
    have hpos_γ : 0 < ordAt hE (wPlace γ) π_wγ := by
      rw [ordAt_pos_iff]
      change Valued.v (algebraMap E (wPlace γ).localField (algebraMap F E π.val)) < 1
      rw [(wPlace γ).valuation_algebraMap]
      exact ((wPlace γ).valSubring.valuation_lt_one_iff _).mp hπ_irr_wγ.not_isUnit
    have hle1_γ : ordAt hE (wPlace γ) π_wγ ≤ 1 := by
      have : IsDiscreteValuationRing (wPlace γ).valSubring := LB4Liuxiv.isDiscreteValuationRing _ hE
      obtain ⟨y, hy⟩ : ∃ y : E, Valued.v (algebraMap E (wPlace γ).localField y - (uniformizerAt hE (wPlace γ)).val) <
          Valued.v (uniformizerAt hE (wPlace γ)).val := by
        have hpos' : 0 < Valued.v.restrict (uniformizerAt hE (wPlace γ)).val :=
          zero_lt_iff.mpr (by simp [(uniformizerAt hE (wPlace γ)).ne_zero])
        let γ0 : (Valued.v (R := (wPlace γ).localField)).ValueGroup₀ˣ :=
          Units.mk0 (Valued.v.restrict (uniformizerAt hE (wPlace γ)).val) hpos'.ne'
        have hopen : IsOpen {z : (wPlace γ).localField | Valued.v.restrict (z - (uniformizerAt hE (wPlace γ)).val) < γ0.val} :=
          (isOpen_restrict_lt γ0).preimage (continuous_id.sub continuous_const)
        obtain ⟨_, hmem, y, rfl⟩ := mem_closure_iff.mp ((wPlace γ).algebraMap_denseRange (uniformizerAt hE (wPlace γ)).val)
          _ hopen (by change Valued.v.restrict ((uniformizerAt hE (wPlace γ)).val - (uniformizerAt hE (wPlace γ)).val) < γ0.val
                      rw [sub_self, map_zero]; exact hpos')
        exact ⟨y, (Valuation.restrict_lt_iff (v := Valued.v)).mp hmem⟩
      have hy_eq : Valued.v (algebraMap E (wPlace γ).localField y) = Valued.v (uniformizerAt hE (wPlace γ)).val := by
        have h1 : algebraMap E (wPlace γ).localField y =
            (algebraMap E (wPlace γ).localField y - (uniformizerAt hE (wPlace γ)).val) + (uniformizerAt hE (wPlace γ)).val := by ring
        rw [h1, Valued.v.map_add_eq_of_lt_right hy]
      have hy_lt : (wPlace γ).valSubring.valuation y < 1 := by
        rw [← (wPlace γ).valuation_algebraMap, hy_eq]; exact val_uniformizerAt_lt_one hE (wPlace γ)
      have hy_mem : y ∈ (wPlace γ).valSubring := ((wPlace γ).valSubring.valuation_le_one_iff y).mp hy_lt.le
      have hy_max : (⟨y, hy_mem⟩ : (wPlace γ).valSubring) ∈ IsLocalRing.maximalIdeal (wPlace γ).valSubring :=
        ((wPlace γ).valSubring.valuation_lt_one_iff ⟨y, hy_mem⟩).mpr hy_lt
      rw [hπ_irr_wγ.maximalIdeal_eq, Ideal.mem_span_singleton] at hy_max
      obtain ⟨c, hc⟩ := hy_max
      have hyc : y = algebraMap F E π.val * c.val := congrArg Subtype.val hc
      have hval_le : Valued.v (uniformizerAt hE (wPlace γ)).val ≤ Valued.v π_wγ.val := by
        rw [← hy_eq, (wPlace γ).valuation_algebraMap, hyc, map_mul]
        change (wPlace γ).valSubring.valuation (algebraMap F E π.val) * (wPlace γ).valSubring.valuation c.val ≤
          Valued.v (algebraMap E (wPlace γ).localField (algebraMap F E π.val))
        rw [(wPlace γ).valuation_algebraMap]
        exact mul_le_of_le_one_right zero_le (((wPlace γ).valSubring.valuation_le_one_iff c.val).mpr c.property)
      rw [val_eq_zpow_ordAt hE (wPlace γ) π_wγ] at hval_le
      conv_lhs at hval_le => rw [← zpow_one (Valued.v (uniformizerAt hE (wPlace γ)).val)]
      exact (zpow_right_strictAnti₀ (zero_lt_iff.mpr (val_uniformizerAt_ne_zero hE (wPlace γ)))
        (val_uniformizerAt_lt_one hE (wPlace γ))).le_iff_ge.mp hval_le
    omega
  have hrat : uniformizerAt hE (wPlace γ) * π_wγ⁻¹ ∈ localUnits (wPlace γ) := by
    rw [← ordAt_eq_zero_iff hE (wPlace γ), ordAt_mul, ordAt_inv_eq hE (wPlace γ),
      ordAt_uniformizerAt, hord_wγ, add_neg_cancel]
  have h1 := hιE_unit γ _ hrat
  rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, map_mul, map_inv₀] at h1
  rw [eq_of_mul_inv_eq_one h1]
  have hπ_img : ι_E γ π_wγ.val = incV V (algebraMap F (BF F) π.val) := by
    change ι_E γ (algebraMap E (wPlace γ).localField (algebraMap F E π.val)) = _
    rw [hιE_alg γ (algebraMap F E π.val), γ.commutes]; rfl
  rw [hπ_img, hπ_val_V]

end PrimeGaloisLocal

end
end GL1PrimeLocal
