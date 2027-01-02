import Mathlib
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.Picard
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.Equations
import Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity.Degree
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.Roots
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.LocalCenter
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.Rationality

-- From wgyhm, Goldbach 5ab07982a0, Apache-2.0. Relocated support module for this proof.
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from the verified Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.OrdComplete.
   The root and tangent-space arguments here use the common SatakeData interface. -/

noncomputable section
namespace ICCDL
open Liuxiv Liuxiv.FunctionFieldIdeleDivisor Liuxiv.FunctionFieldPrincipalDegree

/-- Uniqueness of the generator `< 1` of a cyclic value group. -/
private lemma generator_eq_of_range_eq {K₁ K₂ Γ : Type*} [Field K₁] [Field K₂]
    [LinearOrderedCommGroupWithZero Γ]
    (v₁ : Valuation K₁ Γ) [v₁.IsRankOneDiscrete]
    (v₂ : Valuation K₂ Γ) [v₂.IsRankOneDiscrete]
    (hsurj₁ : Function.Surjective v₁) (hsurj₂ : Function.Surjective v₂) :
    (Valuation.IsRankOneDiscrete.generator v₁ : Γ) =
    (Valuation.IsRankOneDiscrete.generator v₂ : Γ) := by
  let g₁ : Γ := Valuation.IsRankOneDiscrete.generator v₁
  let g₂ : Γ := Valuation.IsRankOneDiscrete.generator v₂
  have hlt₁ : g₁ < 1 := Valuation.IsRankOneDiscrete.generator_lt_one v₁
  have hlt₂ : g₂ < 1 := Valuation.IsRankOneDiscrete.generator_lt_one v₂
  have hpos₁ : 0 < g₁ := Units.zero_lt _
  have hpos₂ : 0 < g₂ := Units.zero_lt _
  obtain ⟨y₂, hy₂⟩ := hsurj₂ g₁
  have hy₂_ne : y₂ ≠ 0 := fun h0 => by rw [h0, map_zero] at hy₂; exact hpos₁.ne' hy₂.symm
  let k : ℤ := Liuxiv.DiscreteValuationOrder.ord v₂ (Units.mk0 y₂ hy₂_ne)
  have hk : g₂ ^ k = g₁ := by
    rw [← hy₂, show v₂ y₂ = v₂ (Units.mk0 y₂ hy₂_ne).val from rfl,
      ← Liuxiv.DiscreteValuationOrder.pow_ord v₂ (Units.mk0 y₂ hy₂_ne)]
  obtain ⟨y₁, hy₁⟩ := hsurj₁ g₂
  have hy₁_ne : y₁ ≠ 0 := fun h0 => by rw [h0, map_zero] at hy₁; exact hpos₂.ne' hy₁.symm
  let l : ℤ := Liuxiv.DiscreteValuationOrder.ord v₁ (Units.mk0 y₁ hy₁_ne)
  have hl : g₁ ^ l = g₂ := by
    rw [← hy₁, show v₁ y₁ = v₁ (Units.mk0 y₁ hy₁_ne).val from rfl,
      ← Liuxiv.DiscreteValuationOrder.pow_ord v₁ (Units.mk0 y₁ hy₁_ne)]
  have hlk_eq : g₁ ^ (l * k) = g₁ := by rw [zpow_mul, hl, hk]
  have hlk : l * k = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : g₁ < g₁ ^ (l * k) := by
        calc g₁ = g₁ ^ (1 : ℤ) := (zpow_one g₁).symm
          _ < g₁ ^ (l * k) := zpow_lt_zpow_right_of_lt_one₀ hpos₁ hlt₁ hlt
      exact h1.ne' hlk_eq
    · have h1 : g₁ ^ (l * k) < g₁ := by
        calc g₁ ^ (l * k) < g₁ ^ (1 : ℤ) := zpow_lt_zpow_right_of_lt_one₀ hpos₁ hlt₁ hgt
          _ = g₁ := zpow_one g₁
      exact h1.ne hlk_eq
  have hk_pos : 0 < k := by
    by_contra hle; push Not at hle
    have hge : (1 : Γ) ≤ g₂ ^ k := by
      calc (1 : Γ) = g₂ ^ (0 : ℤ) := (zpow_zero g₂).symm
        _ ≤ g₂ ^ k := zpow_le_zpow_right_of_le_one₀ hpos₂ hlt₂.le hle
    exact hlt₁.not_ge (hk ▸ hge)
  have hk1 : k = 1 := by
    have hdvd : k ∣ 1 := ⟨l, by rw [mul_comm]; exact hlk.symm⟩
    have := Int.le_of_dvd one_pos hdvd; omega
  rw [hk1, zpow_one] at hk; exact hk.symm

/-- Completeness of `WithVal (ordValuation Valued.v)` from completeness of a rank-1 discrete valued field. -/
private lemma completeSpace_withVal_ord {F0 Γ : Type*} [Field F0]
    [LinearOrderedCommGroupWithZero Γ]
    [Valued F0 Γ] [CompleteSpace F0]
    [(Valued.v : Valuation F0 Γ).IsRankOneDiscrete]
    (hsurj : Function.Surjective (Valued.v : Valuation F0 Γ))
    (π0 : F0) (hπ0 : Valued.v π0 = (Valuation.IsRankOneDiscrete.generator (Valued.v : Valuation F0 Γ) : Γ)) :
    CompleteSpace (WithVal (ordValuation (Valued.v : Valuation F0 Γ))) := by
  let vFv : Valuation F0 Γ := Valued.v
  let vOrd : Valuation F0 (WithZero (Multiplicative ℤ)) := ordValuation vFv
  let K := WithVal vOrd
  let eqvK : F0 ≃+* K := (WithVal.equiv vOrd).symm
  let gFv : Γ := (Valuation.IsRankOneDiscrete.generator vFv : Γ)
  have hgFv_pos : 0 < gFv := Units.zero_lt _
  have hgFv_lt1 : gFv < 1 := Valuation.IsRankOneDiscrete.generator_lt_one vFv
  have hord_g : ∀ (x : F0) (n : ℤ), vOrd x ≤ WithZero.exp n ↔ vFv x ≤ gFv ^ (-n) :=
    ordValuation_le_iff vFv
  have hord_lt_g : ∀ (x : F0) (n : ℤ), vOrd x < WithZero.exp n ↔ vFv x < gFv ^ (-n) := fun x n => by
    constructor
    · intro h
      by_cases hx : x = 0
      · simp [hx, zpow_pos hgFv_pos]
      · have hle : vOrd x ≤ WithZero.exp (n - 1) := by
          rw [show vOrd x = WithZero.exp (-Liuxiv.DiscreteValuationOrder.ord vFv (Units.mk0 x hx)) from
            dif_neg hx] at h ⊢
          rw [WithZero.exp_lt_exp] at h; rw [WithZero.exp_le_exp]; omega
        calc vFv x ≤ gFv ^ (-(n - 1)) := (hord_g x (n - 1)).mp hle
          _ < gFv ^ (-n) := zpow_lt_zpow_right_of_lt_one₀ hgFv_pos hgFv_lt1 (by omega)
    · intro h
      by_contra hge; push Not at hge
      have hx : x ≠ 0 := fun hz => by simp [hz] at hge
      have hle : gFv ^ (-n) ≤ vFv x := by
        rw [show vOrd x = WithZero.exp (-Liuxiv.DiscreteValuationOrder.ord vFv (Units.mk0 x hx)) from
          dif_neg hx] at hge
        rw [WithZero.exp_le_exp] at hge
        rw [show vFv x = vFv (Units.mk0 x hx).val from rfl,
          ← Liuxiv.DiscreteValuationOrder.pow_ord vFv (Units.mk0 x hx)]
        exact zpow_le_zpow_right_of_le_one₀ hgFv_pos hgFv_lt1.le (by omega)
      exact h.not_ge hle
  have hπ0_ne : π0 ≠ 0 := fun h0 => by rw [h0, map_zero] at hπ0; exact hgFv_pos.ne' hπ0.symm
  have hord_π0 : Liuxiv.DiscreteValuationOrder.ord vFv (Units.mk0 π0 hπ0_ne) = 1 := by
    apply (Liuxiv.DiscreteValuationOrder.pow_strictAnti vFv).injective
    dsimp only; rw [Liuxiv.DiscreteValuationOrder.pow_ord, zpow_one]; exact hπ0
  have hvπ0 : Valued.v (eqvK π0) = WithZero.exp (-1 : ℤ) := by
    have hEq : WithVal.equiv vOrd (eqvK π0) = π0 := (WithVal.equiv vOrd).apply_symm_apply _
    change vOrd (WithVal.equiv vOrd (eqvK π0)) = _
    rw [hEq, show vOrd π0 = WithZero.exp (-Liuxiv.DiscreteValuationOrder.ord vFv (Units.mk0 π0 hπ0_ne)) from
      dif_neg hπ0_ne, hord_π0]
  have hex_pow_lt : ∀ {c : Γ}, 0 < c → ∃ n : ℤ, gFv ^ (-n) < c := fun {c} hc => by
    obtain ⟨y, hy⟩ := hsurj c
    have hy0 : y ≠ 0 := fun h0 => by rw [h0, map_zero] at hy; exact hc.ne' hy.symm
    let m : ℤ := Liuxiv.DiscreteValuationOrder.ord vFv (Units.mk0 y hy0)
    refine ⟨-(m + 1), ?_⟩
    rw [neg_neg, ← hy, show vFv y = vFv (Units.mk0 y hy0).val from rfl,
      ← Liuxiv.DiscreteValuationOrder.pow_ord vFv (Units.mk0 y hy0)]
    exact zpow_lt_zpow_right_of_lt_one₀ hgFv_pos hgFv_lt1 (by omega)
  refine ⟨fun {f} hf => ?_⟩
  let f' : Filter F0 := f.map (WithVal.equiv vOrd)
  have hf' : Cauchy f' := by
    rw [Valued.cauchy_iff] at hf ⊢
    refine ⟨hf.1.map _, fun ε => ?_⟩
    have hε_pos : 0 < MonoidWithZeroHom.ValueGroup₀.embedding ε.val := by
      have h0 : (0 : _) < ε.val := zero_lt_iff.mpr ε.ne_zero
      simpa using MonoidWithZeroHom.ValueGroup₀.embedding_strictMono h0
    obtain ⟨n, hn⟩ := hex_pow_lt hε_pos
    have hpow0 : Valued.v (eqvK π0 ^ (-n)) = WithZero.exp n := by
      rw [map_zpow₀, hvπ0, ← WithZero.exp_zsmul]; simp [zsmul_eq_mul]
    let εK : (Valued.v (R := K)).ValueGroup₀ˣ :=
      Units.mk0 (Valued.v.restrict (eqvK π0 ^ (-n)))
        (ne_of_gt ((Valued.v.restrict_pos_iff _).mpr (by rw [hpow0]; exact WithZero.exp_pos)))
    have hεK_emb : MonoidWithZeroHom.ValueGroup₀.embedding εK.val = WithZero.exp n := by
      change MonoidWithZeroHom.ValueGroup₀.embedding (Valued.v.restrict _) = _
      rw [Valuation.embedding_restrict, hpow0]
    obtain ⟨s, hs, hss⟩ := hf.2 εK
    refine ⟨WithVal.equiv vOrd '' s, Filter.image_mem_map hs, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hlt : Valued.v (x - y) < WithZero.exp n := by
      rw [← hεK_emb]
      exact (Valuation.restrict_lt_iff_lt_embedding _).mp (hss y hy x hx)
    have hlt2 : vFv (WithVal.equiv vOrd y - WithVal.equiv vOrd x) < MonoidWithZeroHom.ValueGroup₀.embedding ε.val := by
      rw [show WithVal.equiv vOrd y - WithVal.equiv vOrd x = -(WithVal.equiv vOrd (x - y)) by
        rw [map_sub]; ring, vFv.map_neg]
      exact ((hord_lt_g _ n).mp hlt).trans hn
    exact (Valuation.restrict_lt_iff_lt_embedding _).mpr hlt2
  obtain ⟨y, hy⟩ := CompleteSpace.complete hf'
  refine ⟨eqvK y, fun s hs => ?_⟩
  obtain ⟨εK, hεK⟩ := Valued.mem_nhds.mp hs
  have hεK_pos : 0 < MonoidWithZeroHom.ValueGroup₀.embedding εK.val := by
    have h0 : (0 : _) < εK.val := zero_lt_iff.mpr εK.ne_zero
    simpa using MonoidWithZeroHom.ValueGroup₀.embedding_strictMono h0
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hεK_pos.ne'
  let n : ℤ := Multiplicative.toAdd m
  have hεK_eq : MonoidWithZeroHom.ValueGroup₀.embedding εK.val = WithZero.exp n := by
    rw [← hm]; rfl
  let εFv : (Valued.v (R := F0)).ValueGroup₀ˣ :=
    Units.mk0 (Valued.v.restrict (π0 ^ (-n)))
      (ne_of_gt ((Valued.v.restrict_pos_iff _).mpr (by
        rw [map_zpow₀, hπ0]; exact zpow_pos hgFv_pos _)))
  have hεFv_emb : MonoidWithZeroHom.ValueGroup₀.embedding εFv.val = gFv ^ (-n) := by
    change MonoidWithZeroHom.ValueGroup₀.embedding (Valued.v.restrict _) = _
    rw [Valuation.embedding_restrict, map_zpow₀, hπ0]
  have hnhds : {z : F0 | Valued.v.restrict (z - y) < εFv.val} ∈ nhds y :=
    Valued.mem_nhds.mpr ⟨εFv, fun _ hz => hz⟩
  refine Filter.mem_of_superset (hy hnhds) fun x hx => hεK ?_
  change Valued.v.restrict (x - eqvK y) < εK.val
  rw [Valuation.restrict_lt_iff_lt_embedding, hεK_eq]
  have h1 : vFv (WithVal.equiv vOrd x - y) < gFv ^ (-n) := by
    have := (Valuation.restrict_lt_iff_lt_embedding _).mp hx
    rwa [hεFv_emb] at this
  exact (hord_lt_g _ n).mpr h1

/-- Uniform continuity and continuous extension of `F →+* V.valuation.Completion` to `vP.localField`. -/
private lemma extend_local_to_alg_completion {F : Type} [Field F]
    (v : ValuationSubring F) [v.valuation.IsRankOneDiscrete]
    (V : ValuationSubring (AlgebraicClosure F))
    (hcomap : V.comap (algebraMap F (AlgebraicClosure F)) = v)
    (πF : Fˣ) (hπF : Liuxiv.DiscreteValuationOrder.ord v.valuation πF = 1)
    (gFv : v.ValueGroup) (hgFv_pos : 0 < gFv) (hgFv_lt1 : gFv < 1)
    (hgen : gFv = (Valuation.IsRankOneDiscrete.generator v.valuation : v.ValueGroup)) :
    let B := AlgebraicClosure F
    let E := V.valuation.Completion
    let inc : B →+* E :=
      UniformSpace.Completion.coeRingHom.comp (WithVal.equiv V.valuation).symm.toRingHom
    let γ : V.ValueGroup := Valued.v (inc (algebraMap F B πF.val))
    0 < γ ∧ γ < 1 ∧
    (∀ (x : F) (n : ℤ), v.valuation x ≤ gFv ^ (-n) → Valued.v (inc (algebraMap F B x)) ≤ γ ^ (-n)) ∧
    ∃ ι_loc : UniformSpace.Completion (WithVal v.valuation) →+* E,
      Continuous ι_loc ∧
      (∀ x : F, ι_loc (UniformSpace.Completion.coeRingHom ((WithVal.equiv v.valuation).symm x)) =
        inc (algebraMap F B x)) := by
  let B := AlgebraicClosure F
  let E := V.valuation.Completion
  let inc : B →+* E :=
    UniformSpace.Completion.coeRingHom.comp (WithVal.equiv V.valuation).symm.toRingHom
  let incF : F →+* E := inc.comp (algebraMap F B)
  let γ : V.ValueGroup := Valued.v (incF πF.val)
  have hinc_v : ∀ b : B, Valued.v (inc b) = V.valuation b := fun b =>
    Valued.valuedCompletion_apply (WithVal.toVal V.valuation b)
  have hγ_eq : γ = V.valuation (algebraMap F B πF.val) := hinc_v _
  have hγ_pos : 0 < γ := by
    rw [hγ_eq, zero_lt_iff, ne_eq, Valuation.zero_iff]
    exact (map_ne_zero (algebraMap F B)).mpr πF.ne_zero
  have hπF_lt : v.valuation πF.val < 1 :=
    (Liuxiv.DiscreteValuationOrder.ord_pos_iff v.valuation πF).mp (by omega)
  have hγ_lt1 : γ < 1 := by
    rw [hγ_eq]
    have hB_le : V.valuation (algebraMap F B πF.val) ≤ 1 :=
      (V.valuation_le_one_iff _).mpr (by
        change πF.val ∈ V.comap (algebraMap F B); rw [hcomap]
        exact (v.valuation_le_one_iff _).mp hπF_lt.le)
    have hB_ne : V.valuation (algebraMap F B πF.val) ≠ 1 := fun he => by
      have hinv : v.valuation πF.val⁻¹ ≤ 1 := (v.valuation_le_one_iff _).mpr (by
        rw [← hcomap]; change algebraMap F B πF.val⁻¹ ∈ V
        rw [← V.valuation_le_one_iff, map_inv₀, map_inv₀, he, inv_one])
      rw [map_inv₀] at hinv
      exact hπF_lt.not_ge ((inv_le_one_iff₀.mp hinv).resolve_left (by
        simp [Valuation.zero_iff, πF.ne_zero]))
    exact lt_of_le_of_ne hB_le hB_ne
  have hpow_eq : ∀ y : Fˣ,
      V.valuation (algebraMap F B y.val) = γ ^ Liuxiv.DiscreteValuationOrder.ord v.valuation y := fun y => by
    let n : ℤ := Liuxiv.DiscreteValuationOrder.ord v.valuation y
    have hunit_ord : Liuxiv.DiscreteValuationOrder.ord v.valuation (y * πF⁻¹ ^ n) = 0 := by
      rw [Liuxiv.DiscreteValuationOrder.ord_mul, Liuxiv.DiscreteValuationOrder.ord_zpow,
        Liuxiv.DiscreteValuationOrder.ord_inv, hπF]; omega
    have hu_le : v.valuation (y * πF⁻¹ ^ n).val ≤ 1 :=
      (Liuxiv.DiscreteValuationOrder.ord_nonneg_iff _ _).mp (by omega)
    have hu_ge : v.valuation (y * πF⁻¹ ^ n)⁻¹.val ≤ 1 :=
      (Liuxiv.DiscreteValuationOrder.ord_nonneg_iff _ _).mp (by
        rw [Liuxiv.DiscreteValuationOrder.ord_inv]; omega)
    have huB_le : V.valuation (algebraMap F B (y * πF⁻¹ ^ n).val) ≤ 1 :=
      (V.valuation_le_one_iff _).mpr (by
        change (y * πF⁻¹ ^ n).val ∈ V.comap (algebraMap F B); rw [hcomap]
        exact (v.valuation_le_one_iff _).mp hu_le)
    have huB_ge : V.valuation (algebraMap F B (y * πF⁻¹ ^ n)⁻¹.val) ≤ 1 :=
      (V.valuation_le_one_iff _).mpr (by
        change (y * πF⁻¹ ^ n)⁻¹.val ∈ V.comap (algebraMap F B); rw [hcomap]
        exact (v.valuation_le_one_iff _).mp hu_ge)
    have huB_eq : V.valuation (algebraMap F B (y * πF⁻¹ ^ n).val) = 1 := by
      apply le_antisymm huB_le
      have : (V.valuation (algebraMap F B (y * πF⁻¹ ^ n).val))⁻¹ ≤ 1 := by
        simpa [map_inv₀] using huB_ge
      have hpos : 0 < V.valuation (algebraMap F B (y * πF⁻¹ ^ n).val) :=
        zero_lt_iff.mpr ((Valuation.ne_zero_iff V.valuation).mpr
          ((map_ne_zero (algebraMap F B)).mpr (y * πF⁻¹ ^ n).ne_zero))
      exact (inv_le_one₀ hpos).mp this
    have hy_fac : y.val = (y * πF⁻¹ ^ n).val * πF.val ^ n := by
      have hU : y = (y * πF⁻¹ ^ n) * πF ^ n := by group
      calc y.val = ((y * πF⁻¹ ^ n) * πF ^ n).val := congrArg Units.val hU
        _ = (y * πF⁻¹ ^ n).val * (πF ^ n).val := Units.val_mul _ _
        _ = (y * πF⁻¹ ^ n).val * πF.val ^ n := by rw [Units.val_zpow_eq_zpow_val]
    rw [hy_fac, map_mul, map_zpow₀, map_mul, map_zpow₀, huB_eq, one_mul, hγ_eq]
  have hincF_bd : ∀ (x : F) (n : ℤ), v.valuation x ≤ gFv ^ (-n) →
      Valued.v (incF x) ≤ γ ^ (-n) := fun x n hx => by
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hm : -n ≤ Liuxiv.DiscreteValuationOrder.ord v.valuation (Units.mk0 x hx0) := by
        rw [hgen, show v.valuation x = v.valuation (Units.mk0 x hx0).val from rfl,
          ← Liuxiv.DiscreteValuationOrder.pow_ord v.valuation (Units.mk0 x hx0)] at hx
        exact (Liuxiv.DiscreteValuationOrder.pow_strictAnti _).le_iff_ge.mp hx
      calc Valued.v (incF x) = V.valuation (algebraMap F B x) := hinc_v _
        _ = γ ^ Liuxiv.DiscreteValuationOrder.ord v.valuation (Units.mk0 x hx0) := hpow_eq (Units.mk0 x hx0)
        _ ≤ γ ^ (-n) := zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le hm
  let incW : WithVal v.valuation →+* E := incF.comp (WithVal.equiv v.valuation).toRingHom
  have huc : UniformContinuous incW := by
    have hcont0 : Filter.Tendsto incW (nhds 0) (nhds 0) := by
      rw [Filter.tendsto_def]; intro s hs
      obtain ⟨δ, hδ⟩ := Valued.mem_nhds.mp hs
      have hδ_pos : 0 < MonoidWithZeroHom.ValueGroup₀.embedding δ.val := by
        have h0 : (0 : _) < δ.val := zero_lt_iff.mpr δ.ne_zero
        simpa using MonoidWithZeroHom.ValueGroup₀.embedding_strictMono h0
      obtain ⟨b, hb⟩ := ValuationSubring.valuation_surjective V (MonoidWithZeroHom.ValueGroup₀.embedding δ.val)
      have hb0 : inc b ≠ 0 := fun h0 => by
        have : Valued.v (inc b) = 0 := by rw [h0, map_zero]
        rw [hinc_v, hb] at this; exact hδ_pos.ne' this
      obtain ⟨m, hm1, _⟩ := archimedean_completion_alg v V hcomap πF hπF (inc b) hb0
      let n : ℤ := -(m : ℤ)
      have hn : γ ^ (-n) < MonoidWithZeroHom.ValueGroup₀.embedding δ.val := by
        simpa [n, hinc_v, hb, hγ_eq] using hm1
      have hπ_v : v.valuation πF.val = gFv := by
        rw [hgen]
        calc v.valuation πF.val
            = (Valuation.IsRankOneDiscrete.generator v.valuation : _) ^
                Liuxiv.DiscreteValuationOrder.ord v.valuation πF :=
              (Liuxiv.DiscreteValuationOrder.pow_ord v.valuation πF).symm
          _ = _ := by rw [hπF, zpow_one]
      let εF : (Valued.v (R := WithVal v.valuation)).ValueGroup₀ˣ :=
        Units.mk0 (Valued.v.restrict ((WithVal.equiv v.valuation).symm (πF.val ^ (-n))))
          (ne_of_gt ((Valued.v.restrict_pos_iff _).mpr (by
            change 0 < v.valuation (πF.val ^ (-n)); rw [map_zpow₀, hπ_v]; exact zpow_pos hgFv_pos (-n))))
      have hεF_emb : MonoidWithZeroHom.ValueGroup₀.embedding εF.val = gFv ^ (-n) := by
        change MonoidWithZeroHom.ValueGroup₀.embedding (Valued.v.restrict _) = _
        rw [Valuation.embedding_restrict]
        change v.valuation (πF.val ^ (-n)) = _; rw [map_zpow₀, hπ_v]
      refine Filter.mem_of_superset (Valued.mem_nhds.mpr ⟨εF, fun _ hx => hx⟩) fun x hx => hδ ?_
      change Valued.v.restrict (incW x - 0) < δ.val
      rw [sub_zero, Valuation.restrict_lt_iff_lt_embedding]
      have h1 : v.valuation (WithVal.equiv v.valuation x) ≤ gFv ^ (-n) := by
        have := (Valuation.restrict_lt_iff_lt_embedding _).mp hx
        rw [sub_zero, hεF_emb] at this; exact this.le
      exact (hincF_bd _ n h1).trans_lt hn
    rw [UniformContinuous, uniformity_eq_comap_nhds_zero, uniformity_eq_comap_nhds_zero,
      Filter.tendsto_comap_iff]
    have hsub : Filter.Tendsto (fun p : WithVal v.valuation × WithVal v.valuation => p.2 - p.1)
        (Filter.comap (fun p => p.2 - p.1) (nhds 0)) (nhds 0) := Filter.tendsto_comap
    have heq : (fun p : E × E => p.2 - p.1) ∘ Prod.map incW incW =
        incW ∘ (fun p : WithVal v.valuation × WithVal v.valuation => p.2 - p.1) :=
      funext fun ⟨a, b⟩ => (map_sub incW b a).symm
    change Filter.Tendsto (fun p : WithVal v.valuation × WithVal v.valuation => incW p.2 - incW p.1)
      (Filter.comap (fun p : WithVal v.valuation × WithVal v.valuation => p.2 - p.1) (nhds 0)) (nhds 0)
    have heq' : (fun p : WithVal v.valuation × WithVal v.valuation => incW p.2 - incW p.1) =
        incW ∘ (fun p : WithVal v.valuation × WithVal v.valuation => p.2 - p.1) :=
      funext fun ⟨a, b⟩ => (map_sub incW b a).symm
    rw [heq']; exact hcont0.comp hsub
  refine ⟨hγ_pos, hγ_lt1, hincF_bd, UniformSpace.Completion.extensionHom incW huc.continuous,
    UniformSpace.Completion.continuous_extension, fun x => ?_⟩
  change UniformSpace.Completion.extension incW (↑((WithVal.equiv v.valuation).symm x)) = _
  rw [UniformSpace.Completion.extension_coe huc]; rfl

/-- Bridge from a global function field place `vP` and an extension `V` on `AlgebraicClosure F`
to a complete `WithZero (Multiplicative ℤ)`-valued field `K` mapping continuously to `E = V.valuation.Completion`. -/
lemma ordCompleteField_bridge (p : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (vP : letI : Algebra (ZMod p) F :=
            ((algebraMap (RatFunc (ZMod p)) F).comp
              (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
          letI : Algebra (RatFunc (constSubfield p F)) F := (constRatFuncHom p F).toAlgebra
          GlobalFunctionFieldPlace (constSubfield p F) F)
    (V : ValuationSubring (AlgebraicClosure F))
    (hcomap : V.comap (algebraMap F (AlgebraicClosure F)) = vP.valSubring) :
    let B := AlgebraicClosure F
    let E := V.valuation.Completion
    let inc : B →+* E :=
      UniformSpace.Completion.coeRingHom.comp (WithVal.equiv V.valuation).symm.toRingHom
    ∃ (K : Type) (_ : Field K) (_ : Valued K (WithZero (Multiplicative ℤ))) (_ : CompleteSpace K)
      (ι : K →+* E) (eF : F →+* K) (γ : V.ValueGroup) (π : Kˣ) (gFv : vP.valSubring.ValueGroup),
      0 < γ ∧ γ < 1 ∧ 0 < gFv ∧ gFv < 1 ∧
      (∀ x : F, ι (eF x) = inc (algebraMap F B x)) ∧
      (∀ x : K, ∀ n : ℤ, Valued.v x ≤ WithZero.exp n → Valued.v (ι x) ≤ γ ^ (-n)) ∧
      (∀ y : E, y ≠ 0 → ∃ m : ℕ, γ ^ m < Valued.v y ∧ Valued.v y < γ ^ (-(m : ℤ))) ∧
      Valued.v π.val = WithZero.exp (-1 : ℤ) ∧
      Valued.v (ι π.val) = γ ∧
      (∀ x : K, ∀ n : ℤ, ∃ a : F, Valued.v (x - eF a) ≤ WithZero.exp n) := by
  letI : Algebra (ZMod p) F :=
    ((algebraMap (RatFunc (ZMod p)) F).comp
      (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
  letI : Algebra (RatFunc (constSubfield p F)) F := (constRatFuncHom p F).toAlgebra
  have hkF : IsGlobalFunctionField (constSubfield p F) F := isGlobalFunctionField_constSubfield p F
  let B := AlgebraicClosure F
  let E := V.valuation.Completion
  let inc : B →+* E :=
    UniformSpace.Completion.coeRingHom.comp (WithVal.equiv V.valuation).symm.toRingHom
  let vFv : Valuation vP.localField vP.valSubring.ValueGroup := Valued.v
  haveI : vFv.IsRankOneDiscrete := vP.localValuation_discrete hkF
  haveI : vP.valSubring.valuation.IsRankOneDiscrete := by
    have := isDiscreteValuationRing vP hkF; infer_instance
  let vOrd : Valuation vP.localField (WithZero (Multiplicative ℤ)) := ordValuation vFv
  let K := WithVal vOrd
  let eqvK : vP.localField ≃+* K := (WithVal.equiv vOrd).symm
  let gFv : vP.valSubring.ValueGroup := (Valuation.IsRankOneDiscrete.generator vFv : _)
  have hgFv_pos : 0 < gFv := Units.zero_lt _
  have hgFv_lt1 : gFv < 1 := Valuation.IsRankOneDiscrete.generator_lt_one vFv
  have hgen_eq : gFv = (Valuation.IsRankOneDiscrete.generator vP.valSubring.valuation : _) :=
    generator_eq_of_range_eq vFv vP.valSubring.valuation
      vP.localValuation_surjective vP.valSubring.valuation_surjective
  have hord_g : ∀ (x : vP.localField) (n : ℤ),
      vOrd x ≤ WithZero.exp n ↔ vFv x ≤ gFv ^ (-n) := ordValuation_le_iff vFv
  obtain ⟨πF, hπF⟩ := Liuxiv.DiscreteValuationOrder.exists_order_one vP.valSubring.valuation
  have hπ0_eq : vFv (vP.toLocal πF.val) = gFv := by
    calc vFv (vP.toLocal πF.val)
        = vP.valSubring.valuation πF.val := vP.valuation_algebraMap πF.val
      _ = (Valuation.IsRankOneDiscrete.generator vP.valSubring.valuation : _) ^ (1 : ℤ) := by
          rw [← hπF]; exact (Liuxiv.DiscreteValuationOrder.pow_ord vP.valSubring.valuation πF).symm
      _ = gFv := by rw [zpow_one, ← hgen_eq]
  haveI : CompleteSpace K :=
    completeSpace_withVal_ord vP.localValuation_surjective (vP.toLocal πF.val) hπ0_eq
  obtain ⟨hγ_pos, hγ_lt1, hincF_bd, ι_loc, hι_loc_cont, hι_loc_eq⟩ :=
    extend_local_to_alg_completion vP.valSubring V hcomap πF hπF
      gFv hgFv_pos hgFv_lt1 hgen_eq
  let ι : K →+* E := ι_loc.comp (WithVal.equiv vOrd).toRingHom
  let eF : F →+* K := eqvK.toRingHom.comp vP.toLocal
  let γ : V.ValueGroup := Valued.v (inc (algebraMap F B πF.val))
  have hι_eF : ∀ x : F, ι (eF x) = inc (algebraMap F B x) := fun x => hι_loc_eq x
  have hinc_v : ∀ b : B, Valued.v (inc b) = V.valuation b := fun b =>
    Valued.valuedCompletion_apply (WithVal.toVal V.valuation b)
  have hι_bd : ∀ x : K, ∀ n : ℤ, Valued.v x ≤ WithZero.exp n → Valued.v (ι x) ≤ γ ^ (-n) := by
    intro x n hx
    have hx' : vFv (WithVal.equiv vOrd x) ≤ gFv ^ (-n) := (hord_g _ n).mp hx
    have hcl : IsClosed {y : E | Valued.v y ≤ γ ^ (-n)} := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro y hy; simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hy
      obtain ⟨b, hb⟩ := ValuationSubring.valuation_surjective V (γ ^ (-n))
      let εE : (Valued.v (R := E)).ValueGroup₀ˣ :=
        Units.mk0 (Valued.v.restrict (inc b)) (ne_of_gt ((Valued.v.restrict_pos_iff _).mpr (by
          rw [hinc_v, hb]; exact zpow_pos hγ_pos _)))
      refine Filter.mem_of_superset (Valued.mem_nhds.mpr ⟨εE, fun _ hz => hz⟩) fun z hz => ?_
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le]
      have hdiff : Valued.v (z - y) < Valued.v y := by
        have h1 := (Valuation.restrict_lt_iff_lt_embedding _).mp hz
        change Valued.v (z - y) < MonoidWithZeroHom.ValueGroup₀.embedding (Valued.v.restrict (inc b)) at h1
        rw [Valuation.embedding_restrict, hinc_v, hb] at h1; exact h1.trans hy
      have heq : Valued.v z = Valued.v y := by
        simpa [sub_add_cancel] using val_add_eq_right Valued.v hdiff
      rwa [heq]
    have hopen : IsOpen {z : vP.localField | vFv z ≤ gFv ^ (-n)} := by
      rw [isOpen_iff_mem_nhds]; intro z hz
      let εFv : vFv.ValueGroup₀ˣ :=
        Units.mk0 (vFv.restrict (vP.toLocal (πF.val ^ (-n))))
          (ne_of_gt ((vFv.restrict_pos_iff _).mpr (by
            rw [show vFv (vP.toLocal (πF.val ^ (-n))) = gFv ^ (-n) by
              rw [map_zpow₀ vP.toLocal, map_zpow₀, hπ0_eq]]
            exact zpow_pos hgFv_pos (-n))))
      refine Filter.mem_of_superset (Valued.mem_nhds.mpr ⟨εFv, fun _ hw => hw⟩) fun w hw => ?_
      have h1 : vFv (w - z) ≤ gFv ^ (-n) := by
        have h0 := (Valuation.restrict_lt_iff_lt_embedding _).mp hw
        change vFv (w - z) < MonoidWithZeroHom.ValueGroup₀.embedding (vFv.restrict (vP.toLocal (πF.val ^ (-n)))) at h0
        rw [Valuation.embedding_restrict, show vFv (vP.toLocal (πF.val ^ (-n))) = gFv ^ (-n) by
          rw [map_zpow₀ vP.toLocal, map_zpow₀, hπ0_eq]] at h0
        exact h0.le
      calc vFv w = vFv ((w - z) + z) := by rw [sub_add_cancel]
        _ ≤ max (vFv (w - z)) (vFv z) := vFv.map_add _ _
        _ ≤ gFv ^ (-n) := max_le h1 hz
    have hsub : Set.range vP.toLocal ∩ {z | vFv z ≤ gFv ^ (-n)} ⊆
        ι_loc ⁻¹' {y : E | Valued.v y ≤ γ ^ (-n)} := by
      rintro _ ⟨⟨a, rfl⟩, ha⟩
      change Valued.v (ι_loc (vP.toLocal a)) ≤ γ ^ (-n)
      rw [show ι_loc (vP.toLocal a) = inc (algebraMap F B a) from hι_loc_eq a]
      change vFv (vP.toLocal a) ≤ gFv ^ (-n) at ha
      rw [show vFv (vP.toLocal a) = vP.valSubring.valuation a from vP.valuation_algebraMap a] at ha
      exact hincF_bd a n ha
    have hmem_pre : WithVal.equiv vOrd x ∈ closure (Set.range vP.toLocal ∩ {z | vFv z ≤ gFv ^ (-n)}) := by
      rw [mem_closure_iff]; intro U hU hxU
      obtain ⟨z, hzU, hzR⟩ := mem_closure_iff.mp (vP.algebraMap_denseRange _)
        (U ∩ {z | vFv z ≤ gFv ^ (-n)}) (hU.inter hopen) ⟨hxU, hx'⟩
      exact ⟨z, hzU.1, hzR, hzU.2⟩
    exact (closure_minimal hsub (hcl.preimage hι_loc_cont)) hmem_pre
  let π : Kˣ := Units.map eF.toMonoidHom πF
  have hπ_v : Valued.v π.val = WithZero.exp (-1 : ℤ) := by
    have hne : vP.toLocal πF.val ≠ 0 := (map_ne_zero vP.toLocal).mpr πF.ne_zero
    have hord1 : Liuxiv.DiscreteValuationOrder.ord vFv (Units.mk0 (vP.toLocal πF.val) hne) = 1 := by
      apply (Liuxiv.DiscreteValuationOrder.pow_strictAnti vFv).injective
      dsimp only; rw [Liuxiv.DiscreteValuationOrder.pow_ord, zpow_one]; exact hπ0_eq
    have hEq : WithVal.equiv vOrd π.val = vP.toLocal πF.val := (WithVal.equiv vOrd).apply_symm_apply _
    change vOrd (WithVal.equiv vOrd π.val) = _
    rw [hEq, show vOrd (vP.toLocal πF.val) =
      WithZero.exp (-Liuxiv.DiscreteValuationOrder.ord vFv (Units.mk0 _ hne)) from dif_neg hne, hord1]
  have hπ_ι : Valued.v (ι π.val) = γ := by
    change Valued.v (ι (eF πF.val)) = γ; rw [hι_eF]
  have hdense : ∀ x : K, ∀ n : ℤ, ∃ a : F, Valued.v (x - eF a) ≤ WithZero.exp n := fun x n => by
    have hopen : IsOpen {z : vP.localField | vFv (WithVal.equiv vOrd x - z) < gFv ^ (-n)} := by
      rw [isOpen_iff_mem_nhds]; intro z hz
      let εFv : vFv.ValueGroup₀ˣ :=
        Units.mk0 (vFv.restrict (vP.toLocal (πF.val ^ (-n))))
          (ne_of_gt ((vFv.restrict_pos_iff _).mpr (by
            rw [show vFv (vP.toLocal (πF.val ^ (-n))) = gFv ^ (-n) by
              rw [map_zpow₀ vP.toLocal, map_zpow₀, hπ0_eq]]
            exact zpow_pos hgFv_pos (-n))))
      refine Filter.mem_of_superset (Valued.mem_nhds.mpr ⟨εFv, fun _ hw => hw⟩) fun w hw => ?_
      have h1 : vFv (w - z) < gFv ^ (-n) := by
        have h0 := (Valuation.restrict_lt_iff_lt_embedding _).mp hw
        change vFv (w - z) < MonoidWithZeroHom.ValueGroup₀.embedding (vFv.restrict (vP.toLocal (πF.val ^ (-n)))) at h0
        rw [Valuation.embedding_restrict, show vFv (vP.toLocal (πF.val ^ (-n))) = gFv ^ (-n) by
          rw [map_zpow₀ vP.toLocal, map_zpow₀, hπ0_eq]] at h0
        exact h0
      change vFv (WithVal.equiv vOrd x - w) < gFv ^ (-n)
      rw [show WithVal.equiv vOrd x - w = (WithVal.equiv vOrd x - z) - (w - z) by ring]
      exact (vFv.map_sub _ _).trans_lt (max_lt hz h1)
    obtain ⟨_, hz, a, rfl⟩ := mem_closure_iff.mp (vP.algebraMap_denseRange (WithVal.equiv vOrd x))
      _ hopen (by simp [zpow_pos hgFv_pos])
    exact ⟨a, (hord_g _ n).mpr hz.le⟩
  exact ⟨K, inferInstance, inferInstance, inferInstance, ι, eF, γ, π, gFv,
    hγ_pos, hγ_lt1, hgFv_pos, hgFv_lt1, hι_eF, hι_bd,
    fun y hy => archimedean_completion_alg vP.valSubring V hcomap πF hπF y hy,
    hπ_v, hπ_ι, hdense⟩

end ICCDL
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from the verified Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterOfHv6.
   The root and tangent-space arguments here use the common SatakeData interface. -/

noncomputable section
namespace ICCDL
open MvPolynomial Liuxiv Liuxiv.FunctionFieldIdeleDivisor Liuxiv.FunctionFieldPrincipalDegree
open scoped Matrix

section LocalCenter

private def gMatPoly {Ev : Type} [CommRing Ev] {n m r' s : ℕ}
    (eqv : Fin r' ⊕ Fin s ≃ Fin m ⊕ Fin m) (eEv : Fin m → Matrix (Fin n) (Fin n) Ev)
    (a b : Fin n) : MvPolynomial (Fin r' ⊕ Fin s) Ev :=
  C ((1 : Matrix (Fin n) (Fin n) Ev) a b) + ∑ t : Fin m, C (eEv t a b) * X (eqv.symm (Sum.inl t))

private def pcommPoly {Ev : Type} [CommRing Ev] {n m r' s : ℕ}
    (eqv : Fin r' ⊕ Fin s ≃ Fin m ⊕ Fin m) (eEv : Fin m → Matrix (Fin n) (Fin n) Ev)
    (g0 : Matrix (Fin n) (Fin n) Ev) (i j : Fin n) : MvPolynomial (Fin r' ⊕ Fin s) Ev :=
  (∑ l : Fin n, C (g0 i l) * gMatPoly eqv eEv l j) - (∑ l : Fin n, gMatPoly eqv eEv i l * C (g0 l j))

private lemma pcomm_mem_ideal_add_pow
    {K Ev Γ : Type} [Field K] [Field Ev] [LinearOrderedCommGroupWithZero Γ]
    (vK : Valuation K (WithZero (Multiplicative ℤ)))
    (vE : Valuation Ev Γ)
    (ι : K →+* Ev) {γ : Γ} (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1)
    (hι_bd : ∀ x : K, ∀ n : ℤ, vK x ≤ WithZero.exp n → vE (ι x) ≤ γ ^ (-n))
    (harch : ∀ y : Ev, y ≠ 0 → ∃ m : ℕ, γ ^ m < vE y ∧ vE y < γ ^ (-(m : ℤ)))
    (π : Kˣ) (hπ_v : vK π.val = WithZero.exp (-1 : ℤ)) (hπ_ι : vE (ι π.val) = γ)
    {n m r' s : ℕ} (eqv : Fin r' ⊕ Fin s ≃ Fin m ⊕ Fin m)
    (eEv : Fin m → Matrix (Fin n) (Fin n) Ev)
    (g0 : Matrix (Fin n) (Fin n) Ev)
    (fK : Fin s → MvPolynomial (Fin r' ⊕ Fin s) K)
    (fE : Fin s → MvPolynomial (Fin r' ⊕ Fin s) Ev)
    (hfK_map : ∀ b, MvPolynomial.map ι (fK b) = fE b)
    (hfK0 : ∀ b, eval 0 (fK b) = 0)
    (hJ0K_unit : IsUnit (Matrix.of fun k a : Fin s => eval 0 (pderiv (Sum.inr a) (fK k))).det)
    (vIter : ℕ → Fin s → MvPolynomial (Fin r') K)
    (vStar : (Fin r' → K) → Fin s → K)
    (hvIter1 : ∀ j a, vIter j a ∈ powIdeal K r' 1)
    (hfvIter : ∀ j b, bind₁ (Sum.elim X (vIter j)) (fK b) ∈ powIdeal K r' (j + 1))
    (hCk_ex : ∀ k : ℕ, ∃ Ck : ℕ, ∀ (u' : Fin r' → K) (M : ℕ), Ck ≤ M →
      (∀ t, vK (u' t) ≤ WithZero.exp (-(M : ℤ))) →
      ∀ a : Fin s, vK (vStar u' a - eval u' (vIter k a)) ≤
        WithZero.exp (-((M : ℤ) * (k + 1) - Ck)))
    (M_safe : ℕ)
    (i j : Fin n)
    (hP_zero : ∀ (M : ℕ), M_safe ≤ M → ∀ (u : Fin r' → K),
      (∀ t, vK (u t) ≤ WithZero.exp (-(M : ℤ))) →
      eval (Sum.elim (fun t => ι (u t)) (fun a => ι (vStar u a))) (pcommPoly eqv eEv g0 i j) = 0)
    (k : ℕ) :
    pcommPoly eqv eEv g0 i j ∈
      Ideal.span (Set.range fE) +
        (Ideal.span (Set.range (X : Fin r' ⊕ Fin s → MvPolynomial (Fin r' ⊕ Fin s) Ev))) ^ (k + 1) := by
  let Pcomm := pcommPoly eqv eEv g0 i j
  let vE_p : Fin s → MvPolynomial (Fin r') Ev := fun a => MvPolynomial.map ι (vIter k a)
  let Qk : MvPolynomial (Fin r') Ev := bind₁ (Sum.elim X vE_p) Pcomm
  have hvE1 : ∀ a, vE_p a ∈ powIdeal Ev r' 1 := fun a α hα => by
    have hαK : α ∈ (vIter k a).support := by
      rw [mem_support_iff] at hα ⊢; rw [coeff_map] at hα; exact fun h0 => hα (by rw [h0, map_zero])
    exact hvIter1 k a α hαK
  have hfvE : ∀ b, bind₁ (Sum.elim X vE_p) (fE b) ∈ powIdeal Ev r' (k + 1) := fun b α hα => by
    have hmap : bind₁ (Sum.elim X vE_p) (fE b) =
        MvPolynomial.map ι (bind₁ (Sum.elim X (vIter k)) (fK b)) := by
      rw [← hfK_map b]
      have hsub_eq : (Sum.elim X vE_p : Fin r' ⊕ Fin s → MvPolynomial (Fin r') Ev) =
          fun q => MvPolynomial.map ι (Sum.elim X (vIter k) q) :=
        funext fun q => by cases q <;> simp [vE_p]
      rw [hsub_eq, MvPolynomial.map_bind₁]
    rw [hmap, mem_support_iff, coeff_map] at hα
    exact hfvIter k b α (mem_support_iff.mpr fun h0 => hα (by rw [h0, map_zero]))
  let J0K : Matrix (Fin s) (Fin s) K := Matrix.of fun b a => eval 0 (pderiv (Sum.inr a) (fK b))
  have hJ0E_unit : IsUnit (Matrix.of fun b a : Fin s => eval 0 (pderiv (Sum.inr a) (fE b))).det := by
    have heq : (Matrix.of fun b a : Fin s => eval 0 (pderiv (Sum.inr a) (fE b))) = J0K.map ι := by
      ext b a; dsimp only [Matrix.of_apply, Matrix.map_apply]
      rw [← hfK_map b, pderiv_map, eval_map]; simp [J0K]
    rw [heq]; change IsUnit (ι.mapMatrix J0K).det
    rw [← RingHom.map_det ι]; exact hJ0K_unit.map ι
  have hbound_coeff : ∃ C0 : ℕ, ∀ (l1 l2 : Fin n) (t : Fin m),
      vE (g0 l1 l2 * eEv t l2 j) ≤ γ ^ (-(C0 : ℤ)) ∧
      vE (eEv t i l1 * g0 l1 l2) ≤ γ ^ (-(C0 : ℤ)) := by
    have hq_ex : ∀ q : Fin n × Fin n × Fin m, ∃ c : ℕ,
        vE (g0 q.1 q.2.1 * eEv q.2.2 q.2.1 j) ≤ γ ^ (-(c : ℤ)) ∧
        vE (eEv q.2.2 i q.1 * g0 q.1 q.2.1) ≤ γ ^ (-(c : ℤ)) := fun q => by
      obtain ⟨a1, ha1⟩ : ∃ a1 : ℕ, vE (g0 q.1 q.2.1 * eEv q.2.2 q.2.1 j) ≤ γ ^ (-(a1 : ℤ)) := by
        by_cases hz : g0 q.1 q.2.1 * eEv q.2.2 q.2.1 j = 0
        · exact ⟨0, by simp [hz]⟩
        · obtain ⟨c, _, hc⟩ := harch _ hz; exact ⟨c, hc.le⟩
      obtain ⟨a2, ha2⟩ : ∃ a2 : ℕ, vE (eEv q.2.2 i q.1 * g0 q.1 q.2.1) ≤ γ ^ (-(a2 : ℤ)) := by
        by_cases hz : eEv q.2.2 i q.1 * g0 q.1 q.2.1 = 0
        · exact ⟨0, by simp [hz]⟩
        · obtain ⟨c, _, hc⟩ := harch _ hz; exact ⟨c, hc.le⟩
      exact ⟨max a1 a2,
        ha1.trans (zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by omega)),
        ha2.trans (zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by omega))⟩
    choose nf hnf using hq_ex
    let C0 := Finset.univ.sup nf
    exact ⟨C0, fun l1 l2 t =>
      ⟨(hnf (l1, l2, t)).1.trans (zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by
          have := Finset.le_sup (f := nf) (Finset.mem_univ (l1, l2, t)); omega)),
       (hnf (l1, l2, t)).2.trans (zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by
          have := Finset.le_sup (f := nf) (Finset.mem_univ (l1, l2, t)); omega))⟩⟩
  obtain ⟨C0, hC0⟩ := hbound_coeff
  obtain ⟨Ck, hCk⟩ := hCk_ex k
  have hQk_pow : Qk ∈ powIdeal Ev r' (k + 1) :=
    mem_powIdeal_of_small_eval_gen vK vE ι hγ_pos hγ_lt1 hι_bd harch π hπ_v hπ_ι
      (r := r') (k := k) (C := Ck + C0) (M0 := max M_safe Ck) Qk fun M hM wK hwK => by
      let u : Fin r' → K := fun t => π.val ^ M * wK t
      have hu_le : ∀ t, vK (u t) ≤ WithZero.exp (-(M : ℤ)) := fun t => by
        dsimp [u]; rw [map_mul, map_pow, hπ_v, ← WithZero.exp_nsmul]
        calc WithZero.exp (M • (-1 : ℤ)) * vK (wK t)
            ≤ WithZero.exp (-(M : ℤ)) * 1 :=
              mul_le_mul' (WithZero.exp_le_exp.mpr (by rw [nsmul_eq_mul, mul_neg_one])) (hwK t)
          _ = WithZero.exp (-(M : ℤ)) := mul_one _
      have hdiff_ev : eval (fun t => ι (u t)) Qk =
          eval (Sum.elim (fun t => ι (u t)) (fun a => eval (fun t => ι (u t)) (vE_p a))) Pcomm -
          eval (Sum.elim (fun t => ι (u t)) (fun a => ι (vStar u a))) Pcomm := by
        rw [hP_zero M (le_trans (le_max_left _ _) hM) u hu_le, sub_zero]
        have hcomp : (eval (fun t => ι (u t))).comp (bind₁ (Sum.elim X vE_p)).toRingHom =
            eval (Sum.elim (fun t => ι (u t)) (fun a => eval (fun t => ι (u t)) (vE_p a))) := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp
          · rintro (t | a) <;> simp
        exact congrFun (congrArg DFunLike.coe hcomp) Pcomm
      rw [hdiff_ev]
      have hlin : ∀ (y1 y2 : Fin s → Ev),
          eval (Sum.elim (fun t => ι (u t)) y1) Pcomm -
          eval (Sum.elim (fun t => ι (u t)) y2) Pcomm =
          (∑ l : Fin n, ∑ t : Fin m, g0 i l * eEv t l j *
            (Sum.elim (fun z => ι (u z)) y1 (eqv.symm (Sum.inl t)) -
             Sum.elim (fun z => ι (u z)) y2 (eqv.symm (Sum.inl t)))) -
          (∑ l : Fin n, ∑ t : Fin m, eEv t i l * g0 l j *
            (Sum.elim (fun z => ι (u z)) y1 (eqv.symm (Sum.inl t)) -
             Sum.elim (fun z => ι (u z)) y2 (eqv.symm (Sum.inl t)))) := fun y1 y2 => by
        simp only [Pcomm, pcommPoly, gMatPoly, map_sub, map_add, map_sum, map_mul, eval_C, eval_X,
          Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, Finset.sum_add_distrib]
        have hsub : ∀ (a1 a2 b1 b2 : Ev), (a1 + b1) - (a2 + b2) = (a1 - a2) + (b1 - b2) := by intros; ring
        have h1 : ∀ (c d : Ev) (x y : Ev), c * (d * x) - c * (d * y) = c * d * (x - y) := by intros; ring
        have h2 : ∀ (c d : Ev) (x y : Ev), c * x * d - c * y * d = c * d * (x - y) := by intros; ring
        rw [sub_sub_sub_comm]
        congr 1
        · rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun l _ => by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ => h1 _ _ _ _
        · rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun l _ => by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ => h2 _ _ _ _
      rw [hlin]
      have hcoord_bd : ∀ t : Fin m,
          vE (Sum.elim (fun z => ι (u z)) (fun a => eval (fun z => ι (u z)) (vE_p a)) (eqv.symm (Sum.inl t)) -
            Sum.elim (fun z => ι (u z)) (fun a => ι (vStar u a)) (eqv.symm (Sum.inl t))) ≤
          γ ^ ((M : ℤ) * (k + 1) - Ck) := fun t => by
        cases eqv.symm (Sum.inl t) with
        | inl z => simp
        | inr a =>
          have h1 : eval (fun z => ι (u z)) (vE_p a) = ι (eval u (vIter k a)) := by
            dsimp [vE_p]; rw [eval_map]
            exact (hom_eval₂ (vIter k a) (RingHom.id K) ι u).symm
          simp only [Sum.elim_inr, h1, ← map_sub]
          rw [show eval u (vIter k a) - vStar u a = -(vStar u a - eval u (vIter k a)) from (neg_sub _ _).symm,
            map_neg, vE.map_neg]
          exact (hι_bd _ _ (hCk u M (le_trans (le_max_right _ _) hM) hu_le a)).trans_eq (by
            congr 1; ring)
      refine (vE.map_sub _ _).trans (max_le ?_ ?_)
      · refine val_sum_le vE fun l _ => val_sum_le vE fun t _ => ?_
        rw [map_mul]
        calc vE (g0 i l * eEv t l j) * _
            ≤ γ ^ (-(C0 : ℤ)) * γ ^ ((M : ℤ) * (k + 1) - Ck) := mul_le_mul' (hC0 i l t).1 (hcoord_bd t)
          _ = γ ^ ((M : ℤ) * (k + 1) - (Ck + C0)) := by rw [← zpow_add₀ hγ_pos.ne']; congr 1; omega
      · refine val_sum_le vE fun l _ => val_sum_le vE fun t _ => ?_
        rw [map_mul]
        calc vE (eEv t i l * g0 l j) * _
            ≤ γ ^ (-(C0 : ℤ)) * γ ^ ((M : ℤ) * (k + 1) - Ck) := mul_le_mul' (hC0 l j t).2 (hcoord_bd t)
          _ = γ ^ ((M : ℤ) * (k + 1) - (Ck + C0)) := by rw [← zpow_add₀ hγ_pos.ne']; congr 1; omega
  exact mem_ideal_add_pow_of_iter fE
    (fun b => by
      rw [← hfK_map b, eval_map,
        show (0 : Fin r' ⊕ Fin s → Ev) = ι ∘ (0 : Fin r' ⊕ Fin s → K) from
          funext fun _ => (map_zero ι).symm]
      have h0 : eval₂ (ι.comp (RingHom.id K)) (ι ∘ (0 : Fin r' ⊕ Fin s → K)) (fK b) =
          ι (eval₂ (RingHom.id K) 0 (fK b)) := (hom_eval₂ (fK b) (RingHom.id K) ι 0).symm
      rw [show ι.comp (RingHom.id K) = ι from rfl] at h0
      rw [h0]; change ι (eval 0 (fK b)) = 0; rw [hfK0 b, map_zero])
    _ (fun _ _ => rfl) hJ0E_unit vE_p hvE1 k hfvE Pcomm hQk_pow

private lemma pcomm_eval_zero_of_Q_ev0
    {B Ev : Type} [Field B] [Field Ev]
    {n m r' s : ℕ} (eqv : Fin r' ⊕ Fin s ≃ Fin m ⊕ Fin m)
    (inc : B →+* Ev)
    (_e : Fin m → Matrix (Fin n) (Fin n) B)
    (eEv : Fin m → Matrix (Fin n) (Fin n) Ev)
    (φB : Bool × Fin n × Fin n → MvPolynomial (Fin m ⊕ Fin m) B)
    (φE : Bool × Fin n × Fin n → MvPolynomial (Fin m ⊕ Fin m) Ev)
    (hφE : ∀ z : Bool × Fin n × Fin n, φE z =
      if z.1 = true then C ((1 : Matrix (Fin n) (Fin n) Ev) z.2.1 z.2.2) + ∑ k, C (eEv k z.2.1 z.2.2) * X (Sum.inl k)
      else C ((1 : Matrix (Fin n) (Fin n) Ev) z.2.1 z.2.2) + ∑ k, C (eEv k z.2.1 z.2.2) * X (Sum.inr k))
    (hΦ_comm : (MvPolynomial.map inc).comp (eval₂Hom C φB) = (eval₂Hom C φE).comp (MvPolynomial.map inc))
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (Q_B : Ideal (MvPolynomial (Fin m ⊕ Fin m) B))
    (hmat_in : ∀ q ∈ matrixUnitEqs B n, eval₂Hom C φB q ∈ Q_B)
    (hS_in : ∀ q ∈ S, eval₂Hom C φB (MvPolynomial.map (Int.castRingHom B) q) ∈ Q_B)
    (xE : Fin m ⊕ Fin m → Ev)
    (hQ_ev0 : ∀ q ∈ Q_B, eval xE (MvPolynomial.map inc q) = 0)
    (g0 : Matrix (Fin n) (Fin n) Ev)
    (hcent_unit : ∀ gU : (Matrix (Fin n) (Fin n) Ev)ˣ,
      (∀ q ∈ S, eval₂ (Int.castRingHom Ev) (cdMat gU.val gU.inv) q = 0) →
      gU.val = (1 : Matrix (Fin n) (Fin n) Ev) + ∑ k : Fin m, xE (Sum.inl k) • eEv k →
      Commute g0 gU.val)
    (i j : Fin n) :
    eval (xE ∘ eqv) (pcommPoly eqv eEv g0 i j) = 0 := by
  let gMat : Matrix (Fin n) (Fin n) Ev :=
    (1 : Matrix (Fin n) (Fin n) Ev) + ∑ k : Fin m, xE (Sum.inl k) • eEv k
  let gInv : Matrix (Fin n) (Fin n) Ev :=
    (1 : Matrix (Fin n) (Fin n) Ev) + ∑ k : Fin m, xE (Sum.inr k) • eEv k
  let ΦE : MvPolynomial (Bool × Fin n × Fin n) Ev →+* MvPolynomial (Fin m ⊕ Fin m) Ev := eval₂Hom C φE
  have hΦE_ev : ∀ q, eval xE (ΦE q) = eval (cdMat gMat gInv) q := fun q => by
    have hc : (eval xE).comp ΦE = eval (cdMat gMat gInv) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ΦE]
      · rintro ⟨bl, a0, c0⟩
        cases bl <;> (
          simp only [RingHom.comp_apply, ΦE, eval₂Hom_X', hφE, eval_X, eval_add, eval_C,
            eval_sum, eval_mul, ite_true, ite_false, Bool.false_eq_true, cdMat, gMat, gInv,
            Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          congr 1; exact Finset.sum_congr rfl fun k _ => mul_comm _ _)
    exact congrFun (congrArg DFunLike.coe hc) q
  have hmul1 : gMat * gInv = 1 := by
    ext a0 c0
    have hq : ((∑ l : Fin n, X (true, a0, l) * X (false, l, c0)) - (if a0 = c0 then 1 else 0) :
        MvPolynomial (Bool × Fin n × Fin n) B) ∈ matrixUnitEqs B n := ⟨a0, c0, Or.inl rfl⟩
    have h0 := hQ_ev0 _ (hmat_in _ hq)
    rw [show MvPolynomial.map inc (eval₂Hom C φB _) = ΦE (MvPolynomial.map inc _) from
      congrFun (congrArg DFunLike.coe hΦ_comm) _, hΦE_ev] at h0
    by_cases hac : a0 = c0 <;>
      simpa [map_sub, map_sum, map_mul, cdMat, Matrix.mul_apply, Matrix.one_apply, hac, sub_eq_zero] using h0
  have hmul2 : gInv * gMat = 1 := by
    ext a0 c0
    have hq : ((∑ l : Fin n, X (false, a0, l) * X (true, l, c0)) - (if a0 = c0 then 1 else 0) :
        MvPolynomial (Bool × Fin n × Fin n) B) ∈ matrixUnitEqs B n := ⟨a0, c0, Or.inr rfl⟩
    have h0 := hQ_ev0 _ (hmat_in _ hq)
    rw [show MvPolynomial.map inc (eval₂Hom C φB _) = ΦE (MvPolynomial.map inc _) from
      congrFun (congrArg DFunLike.coe hΦ_comm) _, hΦE_ev] at h0
    by_cases hac : a0 = c0 <;>
      simpa [map_sub, map_sum, map_mul, cdMat, Matrix.mul_apply, Matrix.one_apply, hac, sub_eq_zero] using h0
  let gU : (Matrix (Fin n) (Fin n) Ev)ˣ := ⟨gMat, gInv, hmul1, hmul2⟩
  have hgU_S : ∀ q ∈ S, eval₂ (Int.castRingHom Ev) (cdMat gU.val gU.inv) q = 0 := fun q hq => by
    have h0 := hQ_ev0 _ (hS_in q hq)
    rw [show MvPolynomial.map inc (eval₂Hom C φB _) = ΦE (MvPolynomial.map inc _) from
      congrFun (congrArg DFunLike.coe hΦ_comm) _, hΦE_ev, MvPolynomial.map_map,
      show inc.comp (Int.castRingHom B) = Int.castRingHom Ev from RingHom.ext_int _ _, eval_map] at h0
    exact h0
  have hcomm_g := hcent_unit gU hgU_S rfl
  have h0 := congrArg (fun M : Matrix (Fin n) (Fin n) Ev => M i j) (sub_eq_zero.mpr hcomm_g.eq)
  simpa [pcommPoly, gMatPoly, gU, gMat, map_sub, map_add, map_sum, map_mul,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, mul_comm] using h0

private lemma comm_b_of_pcomm_mem
    {p n m r' s : ℕ} [Fact p.Prime]
    {F B Ev K K₁ : Type} [Field F] [Field B] [Field Ev] [Field K] [Field K₁]
    [Algebra F B] [IsAlgClosed B] [CharP F p] [CharP B p] [CharP Ev p]
    [Algebra (ZMod p) B] [Algebra (ZMod p) Ev] [Algebra (ZMod p) K₁] [Algebra.IsAlgebraic (ZMod p) K₁]
    (inc : B →+* Ev) (ι : K →+* Ev) (eF : F →+* K)
    (hι_eF : ∀ x : F, ι (eF x) = inc (algebraMap F B x))
    (eqv : Fin r' ⊕ Fin s ≃ Fin m ⊕ Fin m)
    (eEv : Fin m → Matrix (Fin n) (Fin n) Ev)
    (b : Fin m → Matrix (Fin n) (Fin n) (ZMod p))
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    (hS : ∀ g : (Matrix (Fin n) (Fin n) B)ˣ,
      g ∈ G ↔ ∀ q ∈ S, eval₂ (Int.castRingHom B) (cdMat g.val g.inv) q = 0)
    (hb_K1 : ∀ k : Fin m, (b k).map (algebraMap (ZMod p) K₁) ∈
      Submodule.span K₁ {M | ∃ g : (Matrix (Fin n) (Fin n) K₁)ˣ,
        (∀ q ∈ S, eval₂ (Int.castRingHom K₁) (cdMat g.val g.inv) q = 0) ∧ g.val = M})
    (J0 : Ideal (MvPolynomial (Bool × Fin n × Fin n) (ZMod p)))
    (Q_F : Ideal (MvPolynomial (Fin m ⊕ Fin m) F))
    (f : Fin s → MvPolynomial (Fin m ⊕ Fin m) F)
    (fK : Fin s → MvPolynomial (Fin r' ⊕ Fin s) K)
    (fE : Fin s → MvPolynomial (Fin r' ⊕ Fin s) Ev)
    (hfK_map : ∀ k, MvPolynomial.map ι (fK k) = fE k)
    (hfK0 : ∀ k, eval 0 (fK k) = 0)
    (hfE_eq : ∀ k, fE k = rename eqv.symm (MvPolynomial.map (inc.comp (algebraMap F B)) (f k)))
    (hf_mem : ∀ k, f k ∈ Q_F)
    (ΨB : Fin m ⊕ Fin m → MvPolynomial (Bool × Fin n × Fin n) B)
    (φB : Bool × Fin n × Fin n → MvPolynomial (Fin m ⊕ Fin m) B)
    (φE : Bool × Fin n × Fin n → MvPolynomial (Fin m ⊕ Fin m) Ev)
    (hφE : ∀ z : Bool × Fin n × Fin n, φE z =
      if z.1 = true then C ((1 : Matrix (Fin n) (Fin n) Ev) z.2.1 z.2.2) + ∑ k, C (eEv k z.2.1 z.2.2) * X (Sum.inl k)
      else C ((1 : Matrix (Fin n) (Fin n) Ev) z.2.1 z.2.2) + ∑ k, C (eEv k z.2.1 z.2.2) * X (Sum.inr k))
    (hΦ_comm : (MvPolynomial.map inc).comp (eval₂Hom C φB) = (eval₂Hom C φE).comp (MvPolynomial.map inc))
    (hJ0_prime : (J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) B))).IsPrime)
    (hJ0_eq_vn : ∀ q : MvPolynomial (Bool × Fin n × Fin n) B,
      q ∈ J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) B)) ↔
        ∀ g ∈ G, eval (cdMat g.val g.inv) q = 0)
    (hJ0_van : ∀ q ∈ J0, ∀ g ∈ G, eval₂ (ZMod.castHom (dvd_refl p) B) (cdMat g.val g.inv) q = 0)
    (hQ_to_J0 : ∀ h ∈ Q_F.map (MvPolynomial.map (algebraMap F B)),
      eval₂ C ΨB h ∈ J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) B)))
    (hΨΦ_mem_J0 : ∀ z : Bool × Fin n × Fin n,
      eval₂ C ΨB (φB z) - X z ∈ J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) B)))
    (hΨ_ev1 : ∀ x : Fin m ⊕ Fin m, eval (cdMat (1 : Matrix (Fin n) (Fin n) B) 1) (ΨB x) = 0)
    (g0 : Matrix (Fin n) (Fin n) Ev)
    (hP_mem_all : ∀ i j : Fin n, ∀ k : ℕ,
      pcommPoly eqv eEv g0 i j ∈ Ideal.span (Set.range fE) +
        (Ideal.span (Set.range (X : Fin r' ⊕ Fin s → MvPolynomial (Fin r' ⊕ Fin s) Ev))) ^ (k + 1)) :
    ∀ k : Fin m, Commute g0 ((b k).map (ZMod.castHom (dvd_refl p) Ev)) := by
  let Z := Bool × Fin n × Fin n
  let ΦB : MvPolynomial Z B →+* MvPolynomial (Fin m ⊕ Fin m) B := eval₂Hom C φB
  let ΦE : MvPolynomial Z Ev →+* MvPolynomial (Fin m ⊕ Fin m) Ev := eval₂Hom C φE
  have hcomm_ij : ∀ i j : Fin n,
      ∃ δ : MvPolynomial Z Ev, eval (cdMat (1 : Matrix (Fin n) (Fin n) Ev) 1) δ ≠ 0 ∧
      δ * ((∑ l : Fin n, C (g0 i l) * X (true, l, j)) -
           (∑ l : Fin n, X (true, i, l) * C (g0 l j))) ∈
        J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) Ev)) := fun i j => by
    obtain ⟨δ0, hδ0_ne, hδ0_mem⟩ := exists_unit_mul_mem_of_mem_add_pow
      (Ideal.span (Set.range fE)) (fun q hq => by
        have hsub : Ideal.span (Set.range fE) ≤ RingHom.ker (eval (0 : Fin r' ⊕ Fin s → Ev)) :=
          Ideal.span_le.mpr fun _ ⟨b0, hb0⟩ => by
            subst hb0; simp only [SetLike.mem_coe, RingHom.mem_ker]
            rw [← hfK_map b0, eval_map,
              show (0 : Fin r' ⊕ Fin s → Ev) = ι ∘ (0 : Fin r' ⊕ Fin s → K) from
                funext fun _ => (map_zero ι).symm]
            have h0 : eval₂ (ι.comp (RingHom.id K)) (ι ∘ (0 : Fin r' ⊕ Fin s → K)) (fK b0) =
                ι (eval₂ (RingHom.id K) 0 (fK b0)) := (hom_eval₂ (fK b0) (RingHom.id K) ι 0).symm
            rw [show ι.comp (RingHom.id K) = ι from rfl] at h0
            rw [h0]; change ι (eval 0 (fK b0)) = 0; rw [hfK0 b0, map_zero]
        exact hsub hq)
      (pcommPoly eqv eEv g0 i j) (hP_mem_all i j)
    let δ1 : MvPolynomial (Fin m ⊕ Fin m) Ev := rename eqv δ0
    let P1 : MvPolynomial (Fin m ⊕ Fin m) Ev := rename eqv (pcommPoly eqv eEv g0 i j)
    have hδ1_mem : δ1 * P1 ∈ (Q_F.map (MvPolynomial.map (algebraMap F B))).map (MvPolynomial.map inc) := by
      have h1 : δ1 * P1 ∈ Ideal.span (Set.range fun b0 => rename eqv (fE b0)) := by
        rw [show δ1 * P1 = rename eqv (δ0 * pcommPoly eqv eEv g0 i j) from (map_mul _ _ _).symm]
        have hm := Ideal.mem_map_of_mem (rename eqv) hδ0_mem
        rw [Ideal.map_span, ← Set.range_comp] at hm
        exact hm
      refine Ideal.span_le.mpr ?_ h1
      rintro _ ⟨b0, rfl⟩
      have hfeq : rename eqv (fE b0) = MvPolynomial.map inc (MvPolynomial.map (algebraMap F B) (f b0)) := by
        rw [hfE_eq b0, rename_rename, show eqv ∘ eqv.symm = id from funext eqv.apply_symm_apply,
          rename_id, AlgHom.id_apply, MvPolynomial.map_map]
      dsimp only
      rw [hfeq]; exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (hf_mem b0))
    let ΨE : (Fin m ⊕ Fin m) → MvPolynomial Z Ev := fun x => MvPolynomial.map inc (ΨB x)
    let ΨEhom : MvPolynomial (Fin m ⊕ Fin m) Ev →+* MvPolynomial Z Ev := eval₂Hom C ΨE
    have hΨ_comm : (MvPolynomial.map inc).comp (eval₂Hom C ΨB) = ΨEhom.comp (MvPolynomial.map inc) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ΨEhom]
      · intro x; simp [ΨEhom, ΨE]
    refine ⟨ΨEhom δ1, ?_, ?_⟩
    · have hcomp : (eval (cdMat (1 : Matrix (Fin n) (Fin n) Ev) 1)).comp ΨEhom = eval 0 := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [ΨEhom]
        · intro x
          simp only [RingHom.comp_apply, ΨEhom, eval₂Hom_X', eval_X, Pi.zero_apply, ΨE, eval_map]
          have h0 := congrArg inc (hΨ_ev1 x)
          rw [map_zero] at h0
          have hcd : inc ∘ cdMat (1 : Matrix (Fin n) (Fin n) B) 1 =
              cdMat (1 : Matrix (Fin n) (Fin n) Ev) 1 := by
            funext ⟨bl, a0, c0⟩; cases bl <;> by_cases hac : a0 = c0 <;> simp [cdMat, Matrix.one_apply, hac]
          rw [← hcd]
          have heq := (hom_eval₂ (ΨB x) (RingHom.id B) inc (cdMat 1 1)).symm
          rw [show inc.comp (RingHom.id B) = inc from rfl] at heq
          exact heq.trans h0
      have heq := congrFun (congrArg DFunLike.coe hcomp) δ1
      simp only [RingHom.comp_apply] at heq
      change eval (cdMat 1 1) (ΨEhom δ1) ≠ 0
      rw [heq]; dsimp [δ1]; rw [eval_rename]
      simpa [Function.comp_def] using hδ0_ne
    · have hmap_mem : ΨEhom (δ1 * P1) ∈ J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) Ev)) := by
        have hsub : ((Q_F.map (MvPolynomial.map (algebraMap F B))).map (MvPolynomial.map inc)).map ΨEhom ≤
            J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) Ev)) := by
          rw [Ideal.map_map]; refine Ideal.map_le_iff_le_comap.mpr fun q hq => ?_
          rw [Ideal.mem_comap, RingHom.comp_apply]
          rw [← show MvPolynomial.map inc (eval₂Hom C ΨB q) = ΨEhom (MvPolynomial.map inc q) from
            congrFun (congrArg DFunLike.coe hΨ_comm) q]
          have hJ := hQ_to_J0 q hq
          have hm := Ideal.mem_map_of_mem (MvPolynomial.map inc) hJ
          rw [Ideal.map_map] at hm
          have hmap_eq : (MvPolynomial.map (σ := Z) inc).comp (MvPolynomial.map (ZMod.castHom (dvd_refl p) B)) =
              MvPolynomial.map (ZMod.castHom (dvd_refl p) Ev) := by
            refine RingHom.ext fun z => ?_
            rw [RingHom.comp_apply, MvPolynomial.map_map]
            exact congrArg (fun φ => MvPolynomial.map φ z)
              (RingHom.ext_zmod (inc.comp (ZMod.castHom (dvd_refl p) B)) (ZMod.castHom (dvd_refl p) Ev))
          rwa [hmap_eq] at hm
        exact hsub (Ideal.mem_map_of_mem ΨEhom hδ1_mem)
      have hP1_eq : P1 = ΦE ((∑ l : Fin n, C (g0 i l) * X (true, l, j)) -
          (∑ l : Fin n, X (true, i, l) * C (g0 l j))) := by
        simp [P1, pcommPoly, gMatPoly, ΦE, hφE, rename_rename, Function.comp_def, map_sub, map_sum, map_mul]
      rw [map_mul] at hmap_mem
      have hdiff_J0 : ΨEhom P1 - ((∑ l : Fin n, C (g0 i l) * X (true, l, j)) -
          (∑ l : Fin n, X (true, i, l) * C (g0 l j))) ∈
          J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) Ev)) := by
        rw [hP1_eq]
        have hgen_J0 : ∀ z : Z, ΨEhom (φE z) - X z ∈ J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) Ev)) := by
          intro z
          have hB : eval₂Hom C ΨB (φB z) - X z ∈ J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) B)) :=
            hΨΦ_mem_J0 z
          have hm := Ideal.mem_map_of_mem (MvPolynomial.map inc) hB
          rw [Ideal.map_map] at hm
          have heq_f : MvPolynomial.map inc (eval₂Hom C ΨB (φB z) - X z) = ΨEhom (φE z) - X z := by
            rw [map_sub, map_X]
            have h1 : MvPolynomial.map inc (eval₂Hom C ΨB (φB z)) = ΨEhom (MvPolynomial.map inc (φB z)) :=
              congrFun (congrArg DFunLike.coe hΨ_comm) (φB z)
            have h2 := congrFun (congrArg DFunLike.coe hΦ_comm) (X z)
            simp only [RingHom.comp_apply, ΦB, ΦE, eval₂Hom_X', map_X] at h2
            rw [h1, h2]
          rw [heq_f] at hm
          have hmap_eq : (MvPolynomial.map (σ := Z) inc).comp (MvPolynomial.map (ZMod.castHom (dvd_refl p) B)) =
              MvPolynomial.map (ZMod.castHom (dvd_refl p) Ev) := by
            refine RingHom.ext fun q => ?_
            rw [RingHom.comp_apply, MvPolynomial.map_map]
            exact congrArg (fun φ => MvPolynomial.map φ q)
              (RingHom.ext_zmod (inc.comp (ZMod.castHom (dvd_refl p) B)) (ZMod.castHom (dvd_refl p) Ev))
          rwa [hmap_eq] at hm
        let q0 := (∑ l : Fin n, C (g0 i l) * X (true, l, j)) -
          (∑ l : Fin n, X (true, i, l) * C (g0 l j))
        let IE : Ideal (MvPolynomial Z Ev) := J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) Ev))
        have hmod : Ideal.Quotient.mk IE (ΨEhom (ΦE q0)) = Ideal.Quotient.mk IE q0 := by
          have hcomp : (Ideal.Quotient.mk IE).comp (ΨEhom.comp ΦE) = Ideal.Quotient.mk IE := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp [ΦE, ΨEhom]
            · intro z; exact Ideal.Quotient.eq.mpr (by
                simp only [RingHom.comp_apply, ΦE, eval₂Hom_X']
                exact hgen_J0 z)
          exact congrFun (congrArg DFunLike.coe hcomp) q0
        exact Ideal.Quotient.eq.mp hmod
      have := (J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) Ev))).sub_mem hmap_mem
        (Ideal.mul_mem_left _ (ΨEhom δ1) hdiff_J0)
      simpa [mul_sub, sub_sub_cancel] using this
  let K_alg := AlgebraicClosure Ev
  letI : Algebra B K_alg := ((algebraMap Ev K_alg).comp inc).toAlgebra
  haveI : IsScalarTower (ZMod p) B K_alg := ⟨fun z x y => by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
    exact congrArg (· * (algebraMap B K_alg x * y))
      (congrFun (congrArg DFunLike.coe
        (RingHom.ext_zmod ((algebraMap B K_alg).comp (algebraMap (ZMod p) B)) (algebraMap (ZMod p) K_alg))) z)⟩
  have hprime_K : (J0.map (MvPolynomial.map (algebraMap (ZMod p) K_alg))).IsPrime :=
    prime_baseChange_algClosed J0 (by
      have heq : (algebraMap (ZMod p) B) = ZMod.castHom (dvd_refl p) B := RingHom.ext_zmod _ _
      rwa [heq])
  have hcomm_mem : ∀ i j : Fin n,
      ((∑ l : Fin n, C (g0 i l) * X (true, l, j)) -
       (∑ l : Fin n, X (true, i, l) * C (g0 l j))) ∈
      J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) Ev)) := fun i j => by
    obtain ⟨δ, hδ_ne, hδ_mem⟩ := hcomm_ij i j
    let q0 : MvPolynomial Z Ev :=
      (∑ l : Fin n, C (g0 i l) * X (true, l, j)) - (∑ l : Fin n, X (true, i, l) * C (g0 l j))
    have hK_mem : MvPolynomial.map (algebraMap Ev K_alg) (δ * q0) ∈
        J0.map (MvPolynomial.map (algebraMap (ZMod p) K_alg)) := by
      have hm := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap Ev K_alg)) hδ_mem
      rw [Ideal.map_map] at hm
      have hmap_eq : (MvPolynomial.map (σ := Z) (algebraMap Ev K_alg)).comp
            (MvPolynomial.map (σ := Z) (ZMod.castHom (dvd_refl p) Ev)) =
          MvPolynomial.map (σ := Z) (algebraMap (ZMod p) K_alg) := by
        refine RingHom.ext fun q => ?_
        rw [RingHom.comp_apply, MvPolynomial.map_map]
        exact congrArg (fun φ => MvPolynomial.map (σ := Z) φ q)
          (RingHom.ext_zmod ((algebraMap Ev K_alg).comp (ZMod.castHom (dvd_refl p) Ev)) (algebraMap (ZMod p) K_alg))
      rwa [hmap_eq] at hm
    rw [map_mul] at hK_mem
    have hnot : MvPolynomial.map (algebraMap Ev K_alg) δ ∉
        J0.map (MvPolynomial.map (algebraMap (ZMod p) K_alg)) := fun hmem => by
      have h0 : eval (cdMat (1 : Matrix (Fin n) (Fin n) K_alg) 1)
          (MvPolynomial.map (algebraMap Ev K_alg) δ) = 0 := by
        have hsub : J0.map (MvPolynomial.map (algebraMap (ZMod p) K_alg)) ≤
            RingHom.ker (eval (cdMat (1 : Matrix (Fin n) (Fin n) K_alg) 1)) := by
          rw [Ideal.map_le_iff_le_comap]; intro q hq
          rw [Ideal.mem_comap, RingHom.mem_ker, eval_map]
          have h1 : eval₂ (ZMod.castHom (dvd_refl p) B) (cdMat 1 1) q = 0 := hJ0_van q hq 1 G.one_mem
          have h2 := congrArg (algebraMap B K_alg) h1
          rw [map_zero, hom_eval₂] at h2
          have hc : (algebraMap B K_alg).comp (ZMod.castHom (dvd_refl p) B) = algebraMap (ZMod p) K_alg :=
            RingHom.ext_zmod _ _
          have hcd : (fun z => algebraMap B K_alg (cdMat (1 : Matrix (Fin n) (Fin n) B) 1 z)) =
              cdMat (1 : Matrix (Fin n) (Fin n) K_alg) 1 :=
            funext fun ⟨bl, u, v⟩ => by cases bl <;> by_cases huv : u = v <;> simp [cdMat, Matrix.one_apply, huv]
          rw [hc, hcd] at h2; exact h2
        exact hsub hmem
      rw [eval_map] at h0
      have hcd : (fun z => algebraMap Ev K_alg (cdMat (1 : Matrix (Fin n) (Fin n) Ev) 1 z)) =
          cdMat (1 : Matrix (Fin n) (Fin n) K_alg) 1 :=
        funext fun ⟨bl, u, v⟩ => by cases bl <;> by_cases huv : u = v <;> simp [cdMat, Matrix.one_apply, huv]
      have h3 : algebraMap Ev K_alg (eval (cdMat (1 : Matrix (Fin n) (Fin n) Ev) 1) δ) = 0 := by
        change algebraMap Ev K_alg (eval₂ (RingHom.id Ev) (cdMat (1 : Matrix (Fin n) (Fin n) Ev) 1) δ) = 0
        rw [hom_eval₂, RingHom.comp_id, hcd]
        exact h0
      exact hδ_ne ((map_eq_zero _).mp h3)
    have hK_c := (hprime_K.mem_or_mem hK_mem).resolve_left hnot
    have hmap_eq : (MvPolynomial.map (σ := Z) (algebraMap Ev K_alg)).comp
          (MvPolynomial.map (σ := Z) (ZMod.castHom (dvd_refl p) Ev)) =
        MvPolynomial.map (σ := Z) (algebraMap (ZMod p) K_alg) := by
      refine RingHom.ext fun q => ?_
      rw [RingHom.comp_apply, MvPolynomial.map_map]
      exact congrArg (fun φ => MvPolynomial.map (σ := Z) φ q)
        (RingHom.ext_zmod ((algebraMap Ev K_alg).comp (ZMod.castHom (dvd_refl p) Ev)) (algebraMap (ZMod p) K_alg))
    have hretract_hyp : MvPolynomial.map (algebraMap Ev K_alg) q0 ∈
        (J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) Ev))).map (MvPolynomial.map (algebraMap Ev K_alg)) := by
      rw [Ideal.map_map, hmap_eq]; exact hK_c
    exact retract_ideal_map (L := Ev) (B := K_alg)
      (I := J0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) Ev))) (f := q0) hretract_hyp
  let ιK1 : K₁ →ₐ[ZMod p] K_alg := IsAlgClosed.lift
  intro k
  have hcomm_K1 : Commute (g0.map (algebraMap Ev K_alg))
      (((b k).map (algebraMap (ZMod p) K₁)).map ιK1.toRingHom) := by
    refine Submodule.span_induction ?_ (by simp [Commute, SemiconjBy])
      (fun x y _ _ hx hy => by
        rw [show (x + y).map ιK1.toRingHom = x.map ιK1.toRingHom + y.map ιK1.toRingHom by ext u v; simp]
        exact hx.add_right hy)
      (fun c x _ hx => by
        rw [show (c • x).map ιK1.toRingHom = ιK1 c • x.map ιK1.toRingHom by ext u v; simp]
        exact hx.smul_right _) (hb_K1 k)
    rintro _ ⟨u, hu, rfl⟩
    let uK : (Matrix (Fin n) (Fin n) K_alg)ˣ :=
      ⟨u.val.map ιK1.toRingHom, u.inv.map ιK1.toRingHom,
        by ext i j; have h := congrArg (fun M : Matrix (Fin n) (Fin n) K₁ => ιK1 (M i j)) u.val_inv
           simp only [Matrix.mul_apply, map_sum, map_mul] at h
           by_cases hij : i = j <;> simpa [Matrix.mul_apply, Matrix.one_apply, hij] using h,
        by ext i j; have h := congrArg (fun M : Matrix (Fin n) (Fin n) K₁ => ιK1 (M i j)) u.inv_val
           simp only [Matrix.mul_apply, map_sum, map_mul] at h
           by_cases hij : i = j <;> simpa [Matrix.mul_apply, Matrix.one_apply, hij] using h⟩
    have huK_J0 : ∀ q ∈ J0, eval₂ (algebraMap (ZMod p) K_alg) (cdMat uK.val uK.inv) q = 0 := by
      intro q hq
      let I0 : Ideal (MvPolynomial Z (ZMod p)) :=
        Ideal.span (MvPolynomial.map (Int.castRingHom (ZMod p)) '' S ∪ matrixUnitEqs (ZMod p) n)
      have hI0_rad : q ∈ I0.radical := by
        have hq_van : MvPolynomial.map (ZMod.castHom (dvd_refl p) B) q ∈
            MvPolynomial.vanishingIdeal B
              (MvPolynomial.zeroLocus B (I0.map (MvPolynomial.map (ZMod.castHom (dvd_refl p) B)))) := by
          rw [MvPolynomial.mem_vanishingIdeal_iff]
          intro pt hpt
          have hmat : ∀ r ∈ matrixUnitEqs B n, eval pt r = 0 := fun r hr => by
            rcases hr with ⟨a0, c0, rfl | rfl⟩
            · have hm0 : ((∑ l : Fin n, X (true, a0, l) * X (false, l, c0)) - (if a0 = c0 then 1 else 0) :
                  MvPolynomial Z (ZMod p)) ∈ I0 :=
                Ideal.subset_span (Or.inr ⟨a0, c0, Or.inl rfl⟩)
              have hmB := Ideal.mem_map_of_mem (MvPolynomial.map (ZMod.castHom (dvd_refl p) B)) hm0
              have := MvPolynomial.mem_zeroLocus_iff.mp hpt _ hmB
              by_cases hac : a0 = c0 <;> simpa [map_sub, map_sum, map_mul, hac] using this
            · have hm0 : ((∑ l : Fin n, X (false, a0, l) * X (true, l, c0)) - (if a0 = c0 then 1 else 0) :
                  MvPolynomial Z (ZMod p)) ∈ I0 :=
                Ideal.subset_span (Or.inr ⟨a0, c0, Or.inr rfl⟩)
              have hmB := Ideal.mem_map_of_mem (MvPolynomial.map (ZMod.castHom (dvd_refl p) B)) hm0
              have := MvPolynomial.mem_zeroLocus_iff.mp hpt _ hmB
              by_cases hac : a0 = c0 <;> simpa [map_sub, map_sum, map_mul, hac] using this
          let gM : Matrix (Fin n) (Fin n) B := Matrix.of fun a0 c0 => pt (true, a0, c0)
          let gI : Matrix (Fin n) (Fin n) B := Matrix.of fun a0 c0 => pt (false, a0, c0)
          have hmul1 : gM * gI = 1 := by
            ext a0 c0; have h := hmat _ ⟨a0, c0, Or.inl rfl⟩
            by_cases hac : a0 = c0 <;> simpa [gM, gI, Matrix.mul_apply, Matrix.one_apply, hac, sub_eq_zero] using h
          have hmul2 : gI * gM = 1 := by
            ext a0 c0; have h := hmat _ ⟨a0, c0, Or.inr rfl⟩
            by_cases hac : a0 = c0 <;> simpa [gM, gI, Matrix.mul_apply, Matrix.one_apply, hac, sub_eq_zero] using h
          let gU : (Matrix (Fin n) (Fin n) B)ˣ := ⟨gM, gI, hmul1, hmul2⟩
          have hpt_eq : pt = cdMat gU.val gU.inv := funext fun ⟨bl, a0, c0⟩ => by cases bl <;> rfl
          have hgU_G : gU ∈ G := (hS gU).mpr fun s0 hs0 => by
            have hm0 : MvPolynomial.map (Int.castRingHom (ZMod p)) s0 ∈ I0 :=
              Ideal.subset_span (Or.inl ⟨s0, hs0, rfl⟩)
            have hmB := Ideal.mem_map_of_mem (MvPolynomial.map (ZMod.castHom (dvd_refl p) B)) hm0
            have h0 : eval (cdMat gU.val gU.inv) (MvPolynomial.map (ZMod.castHom (dvd_refl p) B)
                (MvPolynomial.map (Int.castRingHom (ZMod p)) s0)) = 0 := by
              rw [← hpt_eq]; exact MvPolynomial.mem_zeroLocus_iff.mp hpt _ hmB
            rw [MvPolynomial.map_map,
              show (ZMod.castHom (dvd_refl p) B).comp (Int.castRingHom (ZMod p)) =
                Int.castRingHom B from RingHom.ext_int _ _, eval_map] at h0
            exact h0
          rw [hpt_eq, aeval_def, Algebra.algebraMap_self, eval₂_map]
          have hcomp_z : (RingHom.id B).comp (ZMod.castHom (dvd_refl p) B) = ZMod.castHom (dvd_refl p) B := rfl
          rw [hcomp_z]; exact hJ0_van q hq gU hgU_G
        rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hq_van
        obtain ⟨N, hN⟩ := hq_van
        rw [← map_pow] at hN
        have hN0 : q ^ N ∈ I0 := retract_ideal_map (L := ZMod p) (B := B) (by
          have heq : (algebraMap (ZMod p) B) = ZMod.castHom (dvd_refl p) B := RingHom.ext_zmod _ _
          rwa [heq])
        exact ⟨N, hN0⟩
      obtain ⟨N, hN⟩ := hI0_rad
      have hvan : ∀ r ∈ I0, eval₂ (algebraMap (ZMod p) K_alg) (cdMat uK.val uK.inv) r = 0 := fun r hr => by
        have hsub : I0 ≤ RingHom.ker (eval₂Hom (algebraMap (ZMod p) K_alg) (cdMat uK.val uK.inv)) :=
          Ideal.span_le.mpr fun gen hgen => by
            rw [SetLike.mem_coe, RingHom.mem_ker]; change eval₂ _ _ _ = 0
            rcases hgen with ⟨s0, hs0, rfl⟩ | hmat
            · rw [eval₂_map, show (algebraMap (ZMod p) K_alg).comp (Int.castRingHom (ZMod p)) =
                Int.castRingHom K_alg from RingHom.ext_int _ _]
              have h0 := congrArg ιK1.toRingHom (hu s0 hs0)
              rw [map_zero, hom_eval₂] at h0
              have hc : ιK1.toRingHom.comp (Int.castRingHom K₁) = Int.castRingHom K_alg := RingHom.ext_int _ _
              have hcd : (fun z => ιK1.toRingHom (cdMat u.val u.inv z)) = cdMat uK.val uK.inv :=
                funext fun ⟨bl, a0, c0⟩ => by cases bl <;> rfl
              rw [hc, hcd] at h0; exact h0
            · have hmatK : MvPolynomial.map (algebraMap (ZMod p) K_alg) gen ∈ matrixUnitEqs K_alg n := by
                rcases hmat with ⟨a0, c0, rfl | rfl⟩
                · refine ⟨a0, c0, Or.inl ?_⟩; by_cases hac : a0 = c0 <;> simp [map_sub, map_sum, map_mul, hac]
                · refine ⟨a0, c0, Or.inr ?_⟩; by_cases hac : a0 = c0 <;> simp [map_sub, map_sum, map_mul, hac]
              rw [← eval_map]; exact eval_matrixUnitEqs uK hmatK
        exact hsub hr
      have hpow0 : (eval₂ (algebraMap (ZMod p) K_alg) (cdMat uK.val uK.inv) q) ^ N = 0 := by
        change (eval₂Hom (algebraMap (ZMod p) K_alg) (cdMat uK.val uK.inv) q) ^ N = 0
        rw [← map_pow]; exact hvan _ hN
      have hN_ne : N ≠ 0 := fun h0 => by
        rw [h0, pow_zero] at hN; have h1 := hvan 1 hN
        change eval₂Hom (algebraMap (ZMod p) K_alg) (cdMat uK.val uK.inv) 1 = 0 at h1
        rw [map_one] at h1; exact one_ne_zero h1
      exact (pow_eq_zero_iff hN_ne).mp hpow0
    ext i j
    have h0 : eval (cdMat uK.val uK.inv) (MvPolynomial.map (algebraMap Ev K_alg)
        ((∑ l : Fin n, C (g0 i l) * X (true, l, j)) -
         (∑ l : Fin n, X (true, i, l) * C (g0 l j)))) = 0 := by
      have hm := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap Ev K_alg)) (hcomm_mem i j)
      rw [Ideal.map_map] at hm
      have hsub : J0.map ((MvPolynomial.map (algebraMap Ev K_alg)).comp (MvPolynomial.map (ZMod.castHom (dvd_refl p) Ev))) ≤
          RingHom.ker (eval (cdMat uK.val uK.inv)) := by
        rw [Ideal.map_le_iff_le_comap]; intro q hq
        rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, MvPolynomial.map_map, eval_map,
          show ((algebraMap Ev K_alg).comp (ZMod.castHom (dvd_refl p) Ev)) =
            algebraMap (ZMod p) K_alg from RingHom.ext_zmod _ _]
        exact huK_J0 q hq
      exact hsub hm
    exact sub_eq_zero.mp (by simpa [map_sub, map_sum, map_mul, cdMat, Matrix.mul_apply, uK] using h0)
  have heq_b : ((b k).map (algebraMap (ZMod p) K₁)).map ιK1.toRingHom =
      ((b k).map (ZMod.castHom (dvd_refl p) Ev)).map (algebraMap Ev K_alg) := by
    ext i j; simp only [Matrix.map_apply]
    have hhom : ιK1.toRingHom.comp (algebraMap (ZMod p) K₁) =
        (algebraMap Ev K_alg).comp (ZMod.castHom (dvd_refl p) Ev) := RingHom.ext_zmod _ _
    exact congrFun (congrArg DFunLike.coe hhom) _
  rw [heq_b] at hcomm_K1
  ext i j
  apply (algebraMap Ev K_alg).injective
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) K_alg => M i j) hcomm_K1.eq
  simpa [Matrix.mul_apply, map_sum, map_mul] using h

private lemma mem_lc_of_K
    {F B Ev K Γv : Type} [Field F] [Field B] [Field Ev] [Field K]
    [Algebra F B] [Valued K (WithZero (Multiplicative ℤ))]
    [LinearOrderedCommGroupWithZero Γv] [Valued Ev Γv]
    {n m : ℕ} (hn : 0 < n)
    (G : Subgroup (Matrix (Fin n) (Fin n) B)ˣ)
    (d : (B ≃ₐ[F] B) → G)
    (σ : (B ≃ₐ[F] B) →* Equiv.Perm (Fin n))
    (inc : B →+* Ev) (ι : K →+* Ev) (eF : F →+* K)
    (hι_eF : ∀ x : F, ι (eF x) = inc (algebraMap F B x))
    {γ : Γv} (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1)
    (hι_bd : ∀ x : K, ∀ n0 : ℤ, Valued.v x ≤ WithZero.exp n0 → Valued.v (ι x) ≤ γ ^ (-n0))
    (hex_pow_lt : ∀ {ε : Γv}, 0 < ε → ∃ N : ℕ, γ ^ N < ε)
    (hdense : ∀ x : K, ∀ n0 : ℤ, ∃ a : F, Valued.v (x - eF a) ≤ WithZero.exp n0)
    (e : Fin m → Matrix (Fin n) (Fin n) B)
    (eEv : Fin m → Matrix (Fin n) (Fin n) Ev)
    (heEv : ∀ k, eEv k = (e k).map inc)
    (he_sep : ∀ k i j, IsSeparable F (e k i j))
    (he_fix : ∀ k (g : B ≃ₐ[F] B),
      (d g).val.val * (Matrix.of fun i j => g (e k (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv = e k)
    (aF : Fin m → F) (h1_eqF : (1 : Matrix (Fin n) (Fin n) B) = ∑ k : Fin m, algebraMap F B (aF k) • e k)
    (Ce : ℕ) (hCe : ∀ k i j, Valued.v (eEv k i j) ≤ γ ^ (-(Ce : ℤ)))
    (x : Fin m → K) :
    (1 : Matrix (Fin n) (Fin n) Ev) + ∑ k : Fin m, ι (x k) • eEv k ∈
      closure {M : Matrix (Fin n) (Fin n) Ev | ∃ y : Matrix (Fin n) (Fin n) B,
        (∀ i j, IsSeparable F (y i j)) ∧
        (∀ g : B ≃ₐ[F] B, (d g).val.val * (Matrix.of fun i j => g (y (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv = y) ∧
        ∀ i j, M i j = inc (y i j)} := by
  let tw : (B ≃ₐ[F] B) → Matrix (Fin n) (Fin n) B → Matrix (Fin n) (Fin n) B := fun g y =>
    (d g).val.val * (Matrix.of fun i j => g (y (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
  rw [mem_closure_iff]
  intro U hU hMU
  rw [isOpen_iff_mem_nhds] at hU
  have hball : ∃ ε : Γv, 0 < ε ∧
      ∀ M' : Matrix (Fin n) (Fin n) Ev,
        (∀ i j, Valued.v (M' i j - ((1 : Matrix (Fin n) (Fin n) Ev) +
          ∑ k : Fin m, ι (x k) • eEv k) i j) < ε) → M' ∈ U := by
    have hnh := hU _ hMU
    let U' : Set (Fin n → Fin n → Ev) := U
    have hnh2 : U' ∈ nhds (fun i j => ((1 : Matrix (Fin n) (Fin n) Ev) +
        ∑ k : Fin m, ι (x k) • eEv k) i j) := hnh
    rw [nhds_pi, Filter.mem_pi] at hnh2
    obtain ⟨I1, _, t1, ht1, hsub1⟩ := hnh2
    have hpair : ∀ i : Fin n, ∃ εi : Γv, 0 < εi ∧
        ∀ f : Fin n → Ev, (∀ j, Valued.v (f j - ((1 : Matrix (Fin n) (Fin n) Ev) +
          ∑ k : Fin m, ι (x k) • eEv k) i j) < εi) → f ∈ t1 i := fun i => by
      have hi := ht1 i
      rw [nhds_pi, Filter.mem_pi] at hi
      obtain ⟨I2, _, t2, ht2, hsub2⟩ := hi
      have hεj : ∀ j : Fin n, ∃ εj : Γv, 0 < εj ∧
          ∀ y : Ev, Valued.v (y - ((1 : Matrix (Fin n) (Fin n) Ev) +
            ∑ k : Fin m, ι (x k) • eEv k) i j) < εj → y ∈ t2 j := fun j => by
        obtain ⟨δ, hδ⟩ := Valued.mem_nhds.mp (ht2 j)
        refine ⟨MonoidWithZeroHom.ValueGroup₀.embedding δ.val,
          by simpa using MonoidWithZeroHom.ValueGroup₀.embedding_strictMono (zero_lt_iff.mpr δ.ne_zero),
          fun y hy => hδ ((Valuation.restrict_lt_iff_lt_embedding _).mpr hy)⟩
      choose εj hεj_pos hεj_sub using hεj
      by_cases hne : (Finset.univ : Finset (Fin n)).Nonempty
      · let εi := Finset.univ.inf' hne εj
        have hpos : 0 < εi := by rw [Finset.lt_inf'_iff]; exact fun j _ => hεj_pos j
        exact ⟨εi, hpos, fun f hf => hsub2 fun j _ => hεj_sub j (f j) ((hf j).trans_le (Finset.inf'_le _ (Finset.mem_univ j)))⟩
      · exact ⟨1, one_pos, fun f _ => hsub2 fun j _ => absurd ⟨j, Finset.mem_univ j⟩ hne⟩
    choose εi hεi_pos hεi_sub using hpair
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let ε := Finset.univ.inf' hne εi
    exact ⟨ε, (Finset.lt_inf'_iff _).mpr fun i _ => hεi_pos i, fun M' hM' =>
      hsub1 fun i _ => hεi_sub i (M' i) fun j => (hM' i j).trans_le (Finset.inf'_le _ (Finset.mem_univ i))⟩
  obtain ⟨ε, hε_pos, hε_U⟩ := hball
  obtain ⟨N, hN⟩ := hex_pow_lt hε_pos
  let n0 : ℤ := -((N + Ce : ℕ) : ℤ)
  have hex_a : ∀ k : Fin m, ∃ a : F, Valued.v (x k - eF a) ≤ WithZero.exp n0 :=
    fun k => hdense (x k) n0
  choose aK haK using hex_a
  let y : Matrix (Fin n) (Fin n) B := ∑ k : Fin m, algebraMap F B (aF k + aK k) • e k
  have hy_sep : ∀ i j, IsSeparable F (y i j) := fun i j => by
    have hmem : y i j ∈ separableClosure F B := by
      simp only [y, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine (separableClosure F B).sum_mem fun k _ =>
        (separableClosure F B).mul_mem ((separableClosure F B).algebraMap_mem _)
          (mem_separableClosure_iff.mpr (he_sep k i j))
    exact mem_separableClosure_iff.mp hmem
  have hy_fix : ∀ g : B ≃ₐ[F] B, tw g y = y := fun g => by
    have htw_sum : ∀ (t : Finset (Fin m)) (fn : Fin m → Matrix (Fin n) (Fin n) B),
        tw g (∑ l ∈ t, fn l) = ∑ l ∈ t, tw g (fn l) := fun t fn => by
      induction t using Finset.induction_on with
      | empty =>
        change (d g).val.val * (Matrix.of fun _ _ => g 0) * (d g).val.inv = 0
        rw [show (Matrix.of fun _ _ => g 0 : Matrix (Fin n) (Fin n) B) = 0 by ext i j; exact map_zero g,
          Matrix.mul_zero, Matrix.zero_mul]
      | @insert l t hl ih =>
        rw [Finset.sum_insert hl, Finset.sum_insert hl, ← ih]
        have hm : (Matrix.of fun i j => g ((fn l + ∑ k ∈ t, fn k) (σ g⁻¹ i) (σ g⁻¹ j))) =
            (Matrix.of fun i j => g (fn l (σ g⁻¹ i) (σ g⁻¹ j))) +
            (Matrix.of fun i j => g ((∑ k ∈ t, fn k) (σ g⁻¹ i) (σ g⁻¹ j))) := by
          ext i j; exact map_add g _ _
        simp only [tw, hm, Matrix.mul_add, Matrix.add_mul]
    have htw_smul : ∀ (c : B) (M : Matrix (Fin n) (Fin n) B), tw g (c • M) = g c • tw g M := fun c M => by
      have hm : (Matrix.of fun i j => g ((c • M) (σ g⁻¹ i) (σ g⁻¹ j))) =
          g c • (Matrix.of fun i j => g (M (σ g⁻¹ i) (σ g⁻¹ j))) := by
        ext i j; exact map_mul g c _
      change (d g).val.val * (Matrix.of fun i j => g ((c • M) (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv =
        g c • ((d g).val.val * (Matrix.of fun i j => g (M (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv)
      rw [hm]; ext i j
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    dsimp only [y]; rw [htw_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [htw_smul, g.commutes]; exact congrArg _ (he_fix k g)
  let M' : Matrix (Fin n) (Fin n) Ev := y.map inc
  refine ⟨M', hε_U M' fun i j => ?_, ⟨y, hy_sep, hy_fix, fun _ _ => rfl⟩⟩
  have h1_ev : (1 : Matrix (Fin n) (Fin n) Ev) = ∑ k : Fin m, inc (algebraMap F B (aF k)) • eEv k := by
    ext a c
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) B => inc (M a c)) h1_eqF
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul] at h
    by_cases hac : a = c <;>
      simpa [heEv, Matrix.one_apply, hac, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, map_sum, map_mul] using h
  have hdiff : M' i j - ((1 : Matrix (Fin n) (Fin n) Ev) + ∑ k : Fin m, ι (x k) • eEv k) i j =
      ∑ k : Fin m, ι (eF (aK k) - x k) * eEv k i j := by
    rw [h1_ev]
    simp only [M', y, heEv, Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_add, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sub, hι_eF]; ring
  rw [hdiff]
  refine val_sum_lt Valued.v _ _ hε_pos fun k _ => ?_
  rw [map_mul]
  have h1 : Valued.v (ι (eF (aK k) - x k)) ≤ γ ^ (-n0) :=
    hι_bd _ n0 (by rw [Valued.v.map_sub_swap]; exact haK k)
  calc Valued.v (ι (eF (aK k) - x k)) * Valued.v (eEv k i j)
      ≤ γ ^ (-n0) * γ ^ (-(Ce : ℤ)) := mul_le_mul' h1 (hCe k i j)
    _ = γ ^ (N : ℤ) := by rw [← zpow_add₀ hγ_pos.ne']; congr 1; dsimp [n0]; omega
    _ = γ ^ N := zpow_natCast γ N
    _ < ε := hN

/-- Local center theorem: every element of `Z(H v)` is of the form `TcV.T w t₀` for some
`t₀ : Fin r → (E v)ˣ` satisfying `TcV.ev t₀ d'.1 = 1` for all `d' ∈ D`, and lies in `lc d v`. -/
lemma center_of_H_v (p n r : ℕ) [Fact p.Prime]
    (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [CharP F p] [CharP (AlgebraicClosure F) p]
    (S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ))
    (w : Fin n → TcV.X r) (D : Finset (TcV.X r × TcV.X r))
    (G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ)
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hn : 0 < n)
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S,
      eval₂ (Int.castRingHom (AlgebraicClosure F)) (cdMat g.val g.inv) q = 0)
    (hmd : RPar.Roots.Shape G w D)
    (hσ_G : ∀ g, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (vP : letI : Algebra (ZMod p) F :=
            ((algebraMap (RatFunc (ZMod p)) F).comp
              (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
          letI : Algebra (RatFunc (constSubfield p F)) F := (constRatFuncHom p F).toAlgebra
          GlobalFunctionFieldPlace (constSubfield p F) F)
    (V : ValuationSubring (AlgebraicClosure F))
    (hcomap : V.comap (algebraMap F (AlgebraicClosure F)) = vP.valSubring)
    (m : ℕ) (b : Fin m → Matrix (Fin n) (Fin n) (ZMod p))
    (hb_li : LinearIndependent (ZMod p) b)
    (K₁ : Type) [Field K₁] [Fintype K₁] [Algebra (ZMod p) K₁]
    [Algebra.IsSeparable (ZMod p) K₁] [Normal (ZMod p) K₁]
    (hb_K1 : ∀ k, (b k).map (algebraMap (ZMod p) K₁) ∈
      Submodule.span K₁ {M : Matrix (Fin n) (Fin n) K₁ |
        ∃ g : (Matrix (Fin n) (Fin n) K₁)ˣ,
          (∀ q ∈ S, eval₂ (Int.castRingHom K₁) (cdMat g.val g.inv) q = 0) ∧ g.val = M})
    (hb_span_all : ∀ (E : Type) [Field E] [CharP E p] (g : (Matrix (Fin n) (Fin n) E)ˣ),
      (∀ q ∈ S, eval₂ (Int.castRingHom E) (cdMat g.val g.inv) q = 0) →
      g.val ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E)) ∧
      g.inv ∈ Submodule.span E (Set.range fun k => (b k).map (ZMod.castHom (dvd_refl p) E)))
    (L : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F L] [IsGalois F L]
    (e : Fin m → Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (he_L : ∀ k i j, e k i j ∈ L)
    (he_sep : ∀ k i j, IsSeparable F (e k i j))
    (he_fix : ∀ (k : Fin m) (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F),
      (d g).val.val * (Matrix.of fun i j => g (e k (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv = e k)
    (Cmat : (Matrix (Fin m) (Fin m) L)ˣ)
    (he_eq : ∀ k, e k = ∑ l : Fin m, (Cmat.val k l).val • (b l).map (ZMod.castHom (dvd_refl p) (AlgebraicClosure F)))
    (jv : (Matrix (Fin n) (Fin n) V.valuation.Completion)ˣ)
    (hjv : ∀ q ∈ S, eval₂ (Int.castRingHom V.valuation.Completion) (cdMat jv.val jv.inv) q = 0)
    (Hv : Subgroup (Matrix (Fin n) (Fin n) V.valuation.Completion)ˣ)
    (hHv : let inc : AlgebraicClosure F →+* V.valuation.Completion :=
             UniformSpace.Completion.coeRingHom.comp (WithVal.equiv V.valuation).symm.toRingHom
           let tw := fun (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
             (x : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) =>
             (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
           let lc : Set (Matrix (Fin n) (Fin n) V.valuation.Completion) :=
             closure {a | ∃ x, (∀ i j, IsSeparable F (x i j)) ∧ (∀ g, tw g x = x) ∧
               ∀ i j, a i j = inc (x i j)}
           ∀ g, g ∈ Hv ↔
             (∀ q ∈ S, eval₂ (Int.castRingHom V.valuation.Completion) (cdMat g.val g.inv) q = 0) ∧
             jv.inv * g.val * jv.val ∈ lc)
    (a : Subgroup.center Hv) :
    let inc : AlgebraicClosure F →+* V.valuation.Completion :=
      UniformSpace.Completion.coeRingHom.comp (WithVal.equiv V.valuation).symm.toRingHom
    let tw := fun (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
      (x : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) =>
      (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
    let lc : Set (Matrix (Fin n) (Fin n) V.valuation.Completion) :=
      closure {a | ∃ x, (∀ i j, IsSeparable F (x i j)) ∧ (∀ g, tw g x = x) ∧
        ∀ i j, a i j = inc (x i j)}
    ∃ t0 : Fin r → (V.valuation.Completion)ˣ,
      a.val.val.val = TcV.T w t0 ∧ (∀ d' ∈ D, TcV.ev t0 d'.1 = 1) ∧ a.val.val.val ∈ lc := by
  classical
  let B := AlgebraicClosure F
  let Γ := B ≃ₐ[F] B
  let Ev := V.valuation.Completion
  let Z := Bool × Fin n × Fin n
  let inc : B →+* Ev :=
    UniformSpace.Completion.coeRingHom.comp (WithVal.equiv V.valuation).symm.toRingHom
  let tw : Γ → Matrix (Fin n) (Fin n) B → Matrix (Fin n) (Fin n) B := fun g x =>
    (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
  let lc : Set (Matrix (Fin n) (Fin n) Ev) :=
    closure {x | ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g, tw g y = y) ∧
      ∀ i j, x i j = inc (y i j)}
  letI : Algebra (ZMod p) F :=
    ((algebraMap (RatFunc (ZMod p)) F).comp
      (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
  haveI : CharP Ev p := by
    letI : Algebra F Ev := (inc.comp (algebraMap F B)).toAlgebra
    exact charP_of_injective_algebraMap (algebraMap F Ev).injective p
  letI : Algebra (ZMod p) B := ZMod.algebra B p
  letI : Algebra (ZMod p) Ev := ZMod.algebra Ev p
  haveI : Algebra (RatFunc (constSubfield p F)) F := (constRatFuncHom p F).toAlgebra
  -- Step 1: Coordinate chart at 1 and pivot columns for Newton-Hensel.
  have hvn_prime : ∀ f1 f2 : MvPolynomial Z B,
      (∀ g ∈ G, eval (cdMat g.val g.inv) (f1 * f2) = 0) →
      (∀ g ∈ G, eval (cdMat g.val g.inv) f1 = 0) ∨
      (∀ g ∈ G, eval (cdMat g.val g.inv) f2 = 0) := hmd.1
  have hvn_closed : ∀ g : (Matrix (Fin n) (Fin n) B)ˣ,
      (∀ f1 : MvPolynomial Z B,
        (∀ x ∈ G, eval (cdMat x.val x.inv) f1 = 0) → eval (cdMat g.val g.inv) f1 = 0) → g ∈ G :=
    hmd.2.1
  obtain ⟨J0, aF, Q_F, s, f, Ggen, ΨB, hJ0_prime, hJ0_eq_vn, hJ0_van, h1_eqF, hS_in, hmat_in,
    hQF_ev0, hf_mem, hf_li, hGgen, hGgen_clear, hΦΨ, hQ_to_J0, hΨΦ_mem_J0, hΨΦ_van, hΨ_ev1⟩ :=
    coord_chart_at_one p n F S G d σ hS hvn_prime hvn_closed hσ_G m b hb_li hb_span_all
      L e he_L he_fix Cmat he_eq
  let eEv : Fin m → Matrix (Fin n) (Fin n) Ev := fun k => (e k).map inc
  let φB : Z → MvPolynomial (Fin m ⊕ Fin m) B := fun z =>
    if z.1 then C ((1 : Matrix (Fin n) (Fin n) B) z.2.1 z.2.2) +
        ∑ k : Fin m, C (e k z.2.1 z.2.2) * X (Sum.inl k)
    else C ((1 : Matrix (Fin n) (Fin n) B) z.2.1 z.2.2) +
        ∑ k : Fin m, C (e k z.2.1 z.2.2) * X (Sum.inr k)
  let ΦB : MvPolynomial Z B →+* MvPolynomial (Fin m ⊕ Fin m) B := eval₂Hom C φB
  let φE : Z → MvPolynomial (Fin m ⊕ Fin m) Ev := fun z =>
    if z.1 then C ((1 : Matrix (Fin n) (Fin n) Ev) z.2.1 z.2.2) +
        ∑ k : Fin m, C (eEv k z.2.1 z.2.2) * X (Sum.inl k)
    else C ((1 : Matrix (Fin n) (Fin n) Ev) z.2.1 z.2.2) +
        ∑ k : Fin m, C (eEv k z.2.1 z.2.2) * X (Sum.inr k)
  let ΦE : MvPolynomial Z Ev →+* MvPolynomial (Fin m ⊕ Fin m) Ev := eval₂Hom C φE
  have hΦ_comm : (MvPolynomial.map inc).comp ΦB = ΦE.comp (MvPolynomial.map inc) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [ΦB, ΦE]
    · rintro ⟨bl, i, j⟩
      cases bl <;> by_cases hij : i = j <;>
        simp [ΦB, ΦE, φB, φE, eEv, Matrix.one_apply, hij, map_sum, map_mul, map_add]
  -- Reindex Fin m ⊕ Fin m ≃ Fin (m + m) for exists_pivot_cols.
  let eFin : (Fin m ⊕ Fin m) ≃ Fin (m + m) := finSumFinEquiv
  let JF : Matrix (Fin s) (Fin (m + m)) F :=
    Matrix.of fun k j => eval 0 (pderiv (eFin.symm j) (f k))
  have hJF_li : LinearIndependent F (fun k : Fin s => fun j : Fin (m + m) => JF k j) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hc' : ∑ l : Fin s, c l • (fun j : Fin m ⊕ Fin m => eval 0 (pderiv j (f l))) = 0 := by
      funext j; have := congrFun hc (eFin j)
      simpa [JF, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    exact Fintype.linearIndependent_iff.mp hf_li c hc' k
  obtain ⟨r', eqv0, hJ0_det⟩ := exists_pivot_cols JF hJF_li
  let eqv : (Fin r' ⊕ Fin s) ≃ (Fin m ⊕ Fin m) := eqv0.trans eFin.symm
  -- Step 2: Complete field K with WithZero (Multiplicative ℤ) valuation.
  obtain ⟨K, instFK, instVK, instCK, ι, eF, γ, π, gFv,
    hγ_pos, hγ_lt1, hgFv_pos, hgFv_lt1, hι_eF, hι_bd, harch, hπ_v, hπ_ι, hdense⟩ :=
    ordCompleteField_bridge p F vP V hcomap
  letI := instFK
  letI := instVK
  letI := instCK
  -- Helper: any power of γ can be made smaller than any positive element of V.ValueGroup.
  have hval_inc : ∀ x : B, Valued.v (inc x) = V.valuation x := fun x =>
    Valued.valuedCompletion_apply (WithVal.toVal V.valuation x)
  have hex_pow_lt : ∀ {ε : V.ValueGroup}, 0 < ε → ∃ N : ℕ, γ ^ N < ε := fun {ε} hε => by
    obtain ⟨b0, hb0⟩ := ValuationSubring.valuation_surjective V ε
    have hb0_ne : inc b0 ≠ 0 := fun h0 => by
      have : Valued.v (inc b0) = 0 := by rw [h0, map_zero]
      rw [hval_inc, hb0] at this; exact hε.ne' this
    obtain ⟨N, hN, _⟩ := harch (inc b0) hb0_ne
    exact ⟨N, by rwa [hval_inc, hb0] at hN⟩
  have hmax_val : ∃ C : ℕ, ∀ (k : Fin m) (i j : Fin n), Valued.v (eEv k i j) ≤ γ ^ (-(C : ℤ)) := by
    have h1 : ∀ (x : Ev), ∃ N : ℕ, Valued.v x ≤ γ ^ (-(N : ℤ)) := fun x => by
      by_cases hx : x = 0
      · exact ⟨0, by simp [hx]⟩
      · obtain ⟨N, _, hN⟩ := harch x hx; exact ⟨N, hN.le⟩
    choose Nfn hNfn using fun t : Fin m × Fin n × Fin n => h1 (eEv t.1 t.2.1 t.2.2)
    let C := Finset.univ.sup Nfn
    refine ⟨C, fun k i j => (hNfn (k, i, j)).trans ?_⟩
    exact zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by
      have := Finset.le_sup (f := Nfn) (Finset.mem_univ (k, i, j)); omega)
  obtain ⟨Ce, hCe⟩ := hmax_val
  -- Helper: 1 + ∑ k, ι (x k) • eEv k ∈ lc!
  have hmem_lc : ∀ x : Fin m → K,
      (1 : Matrix (Fin n) (Fin n) Ev) + ∑ k : Fin m, ι (x k) • eEv k ∈ lc :=
    mem_lc_of_K hn G d σ inc ι eF hι_eF hγ_pos hγ_lt1 hι_bd hex_pow_lt hdense
      e eEv (fun _ => rfl) he_sep he_fix aF h1_eqF Ce hCe
  -- Step 3: Reindex f via eqv and apply newton_hensel over K!
  let fK : Fin s → MvPolynomial (Fin r' ⊕ Fin s) K := fun k =>
    rename eqv.symm (MvPolynomial.map eF (f k))
  let fE : Fin s → MvPolynomial (Fin r' ⊕ Fin s) Ev := fun k =>
    rename eqv.symm (MvPolynomial.map (inc.comp (algebraMap F B)) (f k))
  have hfK_map : ∀ k, MvPolynomial.map ι (fK k) = fE k := fun k => by
    dsimp [fK, fE]
    rw [map_rename, MvPolynomial.map_map,
      show ι.comp eF = inc.comp (algebraMap F B) from RingHom.ext hι_eF]
  have hfK0 : ∀ k, eval 0 (fK k) = 0 := fun k => by
    dsimp [fK]; rw [eval_rename, eval_map]
    have := congrArg eF (hQF_ev0 (f k) (hf_mem k))
    rw [map_zero] at this
    simpa [hom_eval₂, Function.comp_def] using this
  let J0K : Matrix (Fin s) (Fin s) K := Matrix.of fun k a => eval 0 (pderiv (Sum.inr a) (fK k))
  have hJ0K_eq : J0K = (Matrix.of fun k a => JF k (eqv0 (Sum.inr a))).map eF := by
    ext k a; dsimp [J0K, JF]
    have hpr : pderiv (Sum.inr a) (rename eqv.symm (MvPolynomial.map eF (f k))) =
        rename eqv.symm (pderiv (eqv (Sum.inr a)) (MvPolynomial.map eF (f k))) := by
      simpa [eqv.apply_symm_apply] using
        pderiv_rename (f := eqv.symm) eqv.symm.injective (eqv (Sum.inr a)) (MvPolynomial.map eF (f k))
    rw [hpr, eval_rename, pderiv_map]
    have h0comp : (0 : Fin r' ⊕ Fin s → K) ∘ eqv.symm = 0 := funext fun _ => rfl
    rw [h0comp, eval_map]
    have hev : eval₂ eF (0 : Fin m ⊕ Fin m → K) (pderiv (eqv (Sum.inr a)) (f k)) =
        eF (eval 0 (pderiv (eqv (Sum.inr a)) (f k))) := by
      simp [hom_eval₂]
    rw [hev]; simp [eqv]
  have hJ0K_unit : IsUnit J0K.det := by
    rw [hJ0K_eq, show (Matrix.of fun k a => JF k (eqv0 (Sum.inr a))).map eF =
      eF.mapMatrix (Matrix.of fun k a => JF k (eqv0 (Sum.inr a))) from rfl, ← RingHom.map_det eF]
    exact hJ0_det.map eF
  obtain ⟨vIter, N0, vStar, hvIter1, hfvIter, hNH⟩ :=
    newton_hensel π hπ_v fK hfK0 J0K (fun _ _ => rfl) hJ0K_unit
  -- Step 4: For each h ∈ Ggen, δ_h does not vanish near 0!
  choose δh hδh_ne hδh_mem using fun h : {x // x ∈ Ggen} => hGgen_clear h.val h.property
  -- Extract C0 + Cv0 from hNH at 0!
  obtain ⟨_, _, hNH_all⟩ := hNH (fun _ => 0) (fun _ => by simp)
  obtain ⟨C0_raw, hC0_raw⟩ := hNH_all 0
  have hCv0_ex : ∃ Cv0 : ℕ, ∀ (a : Fin s) (α : Fin r' →₀ ℕ), α ∈ (vIter 0 a).support →
      Valued.v ((vIter 0 a).coeff α) ≤ WithZero.exp (Cv0 : ℤ) := by
    let Cv0 : ℕ := Finset.univ.sup fun a => (vIter 0 a).support.sup fun α => valExpNat (Valued.v ((vIter 0 a).coeff α))
    refine ⟨Cv0, fun a α hα => (le_exp_valExpNat _).trans (WithZero.exp_le_exp.mpr ?_)⟩
    exact_mod_cast (Finset.le_sup (f := fun α => valExpNat (Valued.v ((vIter 0 a).coeff α))) hα).trans
      (Finset.le_sup (f := fun a => (vIter 0 a).support.sup fun α => valExpNat (Valued.v ((vIter 0 a).coeff α))) (Finset.mem_univ a))
  obtain ⟨Cv0, hCv0⟩ := hCv0_ex
  let Cv_tot : ℕ := max C0_raw Cv0
  have hvStar_small : ∀ (u : Fin r' → K) (M : ℕ), max N0 Cv_tot ≤ M →
      (∀ t, Valued.v (u t) ≤ WithZero.exp (-(M : ℤ))) →
      ∀ a, Valued.v (vStar u a) ≤ WithZero.exp (-((M : ℤ) - Cv_tot)) := fun u M hM hu a => by
    have h1 := hC0_raw u M (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM) hu a
    have h2 : Valued.v (eval u (vIter 0 a)) ≤ WithZero.exp (-((M : ℤ) - Cv0)) := by
      rw [eval_eq']
      refine val_sum_le Valued.v fun α hα => ?_
      have hdeg : 1 ≤ α.sum (fun _ e => e) := by
        have hpos : 0 < α.sum (fun _ e => e) := by
          by_contra hz; push Not at hz
          have h0 : α = 0 := by
            ext t; by_contra ht
            have : α t ≤ α.sum (fun _ e => e) :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr ht)
            exact ht (Nat.eq_zero_of_le_zero (this.trans hz))
          have := hvIter1 0 a α hα; rw [h0, Finsupp.sum_zero_index] at this; omega
        omega
      rw [map_mul, map_prod]
      have hsupp : ∏ x : Fin r', Valued.v (u x ^ α x) =
          ∏ t ∈ α.support, Valued.v (u t ^ α t) :=
        (Finset.prod_subset (Finset.subset_univ _) fun t _ ht => by
          rw [Finsupp.notMem_support_iff.mp ht, pow_zero, map_one]).symm
      rw [hsupp]
      have hprod : ∏ t ∈ α.support, Valued.v (u t ^ α t) ≤
          WithZero.exp (-((M : ℤ) * (α.sum (fun _ e => e) : ℤ))) := by
        have : ∀ t ∈ α.support, Valued.v (u t ^ α t) ≤ WithZero.exp (-((M : ℤ) * (α t : ℤ))) := fun t _ => by
          rw [map_pow]
          calc Valued.v (u t) ^ α t ≤ (WithZero.exp (-(M : ℤ))) ^ α t := pow_le_pow_left' (hu t) _
            _ = WithZero.exp ((α t : ℤ) * (-(M : ℤ))) := by rw [← WithZero.exp_nsmul, nsmul_eq_mul]
            _ = WithZero.exp (-((M : ℤ) * (α t : ℤ))) := by congr 1; ring
        calc ∏ t ∈ α.support, Valued.v (u t ^ α t)
            ≤ ∏ t ∈ α.support, WithZero.exp (-((M : ℤ) * (α t : ℤ))) :=
              Finset.prod_le_prod this
          _ = WithZero.exp (∑ t ∈ α.support, -((M : ℤ) * (α t : ℤ))) := by
              clear this hα hdeg
              induction α.support using Finset.cons_induction with
              | empty => exact WithZero.exp_zero.symm
              | cons a s ha ih =>
                rw [Finset.prod_cons, Finset.sum_cons, ih, ← WithZero.exp_add]
          _ = _ := by
              congr 1; rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; rfl
      calc Valued.v ((vIter 0 a).coeff α) * ∏ t ∈ α.support, Valued.v (u t ^ α t)
          ≤ WithZero.exp (Cv0 : ℤ) * WithZero.exp (-((M : ℤ) * (α.sum (fun _ e => e) : ℤ))) :=
            mul_le_mul' (hCv0 a α hα) hprod
        _ = WithZero.exp ((Cv0 : ℤ) + -((M : ℤ) * (α.sum (fun _ e => e) : ℤ))) := by rw [← WithZero.exp_add]
        _ ≤ WithZero.exp (-((M : ℤ) - Cv0)) := WithZero.exp_le_exp.mpr (by nlinarith)
    have hsplit : vStar u a = (vStar u a - eval u (vIter 0 a)) + eval u (vIter 0 a) := by ring
    rw [hsplit]
    exact (Valued.v.map_add _ _).trans (max_le
      (h1.trans (WithZero.exp_le_exp.mpr (by
        have : (C0_raw : ℤ) ≤ Cv_tot := by exact_mod_cast le_max_left C0_raw Cv0
        simp only [Nat.cast_zero, zero_add, mul_one]; omega)))
      (h2.trans (WithZero.exp_le_exp.mpr (by
        have : (Cv0 : ℤ) ≤ Cv_tot := by exact_mod_cast le_max_right C0_raw Cv0
        omega))))
  -- Step 4b: Obtain uniform Mδ for all h ∈ Ggen.
  have hδ_nz2 : ∃ Mδ : ℕ, ∀ (h : {x // x ∈ Ggen}) (x : Fin m ⊕ Fin m → K),
      (∀ j, Valued.v (x j) ≤ WithZero.exp (-(Mδ : ℤ))) →
      eval (fun j => ι (x j)) (MvPolynomial.map inc (δh h)) ≠ 0 := by
    have hone : ∀ h : {x // x ∈ Ggen}, ∃ Mh : ℕ, ∀ x : Fin m ⊕ Fin m → K,
        (∀ j, Valued.v (x j) ≤ WithZero.exp (-(Mh : ℤ))) →
        eval (fun j => ι (x j)) (MvPolynomial.map inc (δh h)) ≠ 0 := fun h => by
      let δE := MvPolynomial.map inc (δh h)
      have h0 : eval 0 δE ≠ 0 := by
        dsimp [δE]; rw [eval_map]
        simpa [hom_eval₂] using (map_ne_zero inc).mpr (hδh_ne h)
      have hpos : 0 < Valued.v (eval 0 δE) := zero_lt_iff.mpr (by rwa [ne_eq, Valuation.zero_iff])
      obtain ⟨Nδ, hNδ⟩ := hex_pow_lt hpos
      have hcb : ∃ Cδ : ℕ, ∀ α ∈ δE.support, Valued.v (δE.coeff α) ≤ γ ^ (-(Cδ : ℤ)) := by
        have h1 : ∀ α : δE.support, ∃ k : ℕ, Valued.v (δE.coeff α.val) ≤ γ ^ (-(k : ℤ)) := fun α => by
          by_cases hz : δE.coeff α.val = 0
          · exact ⟨0, by simp [hz]⟩
          · obtain ⟨k, _, hk⟩ := harch _ hz; exact ⟨k, hk.le⟩
        choose nf hnf using h1
        let Cδ := Finset.univ.sup nf
        exact ⟨Cδ, fun α hα => (hnf ⟨α, hα⟩).trans (zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by
          have := Finset.le_sup (f := nf) (Finset.mem_univ (⟨α, hα⟩ : δE.support)); omega))⟩
      obtain ⟨Cδ, hCδ⟩ := hcb
      refine ⟨Nδ + Cδ + 1, fun x hx => ?_⟩
      have hdiff : eval (fun j => ι (x j)) δE - eval 0 δE =
          ∑ α ∈ δE.support.filter (fun α => α ≠ 0),
            δE.coeff α * ∏ j ∈ α.support, (ι (x j)) ^ α j := by
        have hev0 : eval (0 : Fin m ⊕ Fin m → Ev) δE = δE.coeff 0 := by
          rw [eval_eq', Finset.sum_eq_single 0]
          · simp
          · intro α _ hα
            obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hα
            rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj]), mul_zero]
          · intro hns; simp [notMem_support_iff.mp hns]
        rw [hev0, eval_eq']
        have hsplit : δE.support = insert 0 (δE.support.erase 0) := by
          by_cases h0s : 0 ∈ δE.support
          · exact (Finset.insert_erase h0s).symm
          · exfalso; exact h0 (by rw [hev0]; exact notMem_support_iff.mp h0s)
        conv_lhs => rw [hsplit]
        rw [Finset.sum_insert (Finset.notMem_erase _ _)]
        simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, add_sub_cancel_left]
        rw [show δE.support.erase 0 = δE.support.filter (fun α => α ≠ 0) by
          ext α; simp [Finset.mem_erase, Finset.mem_filter, and_comm]]
        exact Finset.sum_congr rfl fun α _ => by
          congr 1; exact (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
            rw [Finsupp.notMem_support_iff.mp hi, pow_zero]).symm
      have hlt : Valued.v (eval (fun j => ι (x j)) δE - eval 0 δE) < Valued.v (eval 0 δE) := by
        rw [hdiff]; refine val_sum_lt Valued.v _ _ hpos fun α hα => ?_
        obtain ⟨hαs, hαne⟩ := Finset.mem_filter.mp hα
        have hdeg : 1 ≤ α.sum (fun _ e => e) := by
          obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hαne
          simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
          have := Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj)
          have hsum_eq : α.sum (fun _ e => e) = ∑ x ∈ α.support, α x := rfl
          rw [hsum_eq]; omega
        rw [map_mul, map_prod]
        have hprod : ∏ j ∈ α.support, Valued.v (ι (x j) ^ α j) ≤
            γ ^ (((Nδ + Cδ + 1 : ℕ) : ℤ) * (α.sum (fun _ e => e) : ℤ)) := by
          have : ∀ j ∈ α.support, Valued.v (ι (x j) ^ α j) ≤
              γ ^ (((Nδ + Cδ + 1 : ℕ) : ℤ) * (α j : ℤ)) := fun j _ => by
            rw [map_pow]
            calc Valued.v (ι (x j)) ^ α j
                ≤ (γ ^ ((Nδ + Cδ + 1 : ℕ) : ℤ)) ^ α j :=
                  pow_le_pow_left' (by simpa using hι_bd (x j) (-((Nδ + Cδ + 1 : ℕ) : ℤ)) (hx j)) _
              _ = γ ^ (((Nδ + Cδ + 1 : ℕ) : ℤ) * (α j : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
          calc ∏ j ∈ α.support, Valued.v (ι (x j) ^ α j)
              ≤ ∏ j ∈ α.support, γ ^ (((Nδ + Cδ + 1 : ℕ) : ℤ) * (α j : ℤ)) :=
                Finset.prod_le_prod this
            _ = γ ^ (∑ j ∈ α.support, ((Nδ + Cδ + 1 : ℕ) : ℤ) * (α j : ℤ)) := by
                clear this hα hαs hαne hdeg
                induction α.support using Finset.cons_induction with
                | empty => simp
                | cons a s ha ih =>
                  rw [Finset.prod_cons, Finset.sum_cons, ih, ← zpow_add₀ hγ_pos.ne']
            _ = _ := by rw [← Finset.mul_sum]; rfl
        calc Valued.v (δE.coeff α) * ∏ j ∈ α.support, Valued.v (ι (x j) ^ α j)
            ≤ γ ^ (-(Cδ : ℤ)) * γ ^ (((Nδ + Cδ + 1 : ℕ) : ℤ) * (α.sum (fun _ e => e) : ℤ)) :=
              mul_le_mul' (hCδ α hαs) hprod
          _ = γ ^ (-(Cδ : ℤ) + ((Nδ + Cδ + 1 : ℕ) : ℤ) * (α.sum (fun _ e => e) : ℤ)) := by
              rw [← zpow_add₀ hγ_pos.ne']
          _ ≤ γ ^ (Nδ : ℤ) := zpow_le_zpow_right_of_le_one₀ hγ_pos hγ_lt1.le (by
              have h1 : (1 : ℤ) ≤ α.sum (fun _ e => (e : ℤ)) := by exact_mod_cast hdeg
              push_cast; nlinarith)
          _ = γ ^ Nδ := zpow_natCast _ _
          _ < Valued.v (eval 0 δE) := hNδ
      intro hz; rw [hz, zero_sub, Valued.v.map_neg] at hlt; exact lt_irrefl _ hlt
    choose Mh hMh using hone
    exact ⟨Finset.univ.sup Mh, fun h x hx => hMh h x fun j => (hx j).trans (WithZero.exp_le_exp.mpr (by
      have := Finset.le_sup (f := Mh) (Finset.mem_univ h); omega))⟩
  obtain ⟨Mδ, hMδ⟩ := hδ_nz2
  let M_safe : ℕ := max N0 Cv_tot + Mδ
  -- Step 6: Build commutator polynomials P_{ij} and prove δ_{ij} * P_{ij} ∈ Ideal.span fE!
  let g0 : (Matrix (Fin n) (Fin n) Ev)ˣ := jv⁻¹ * a.val.val * jv
  have hg0_eqs : ∀ q ∈ S, eval₂ (Int.castRingHom Ev) (cdMat g0.val g0.inv) q = 0 :=
    (eqsSubgroup p n hS Ev).mul_mem
      ((eqsSubgroup p n hS Ev).mul_mem ((eqsSubgroup p n hS Ev).inv_mem hjv) ((hHv a.val.val).mp a.val.property).1)
      hjv
  let gMatP : Fin n → Fin n → MvPolynomial (Fin r' ⊕ Fin s) Ev := gMatPoly eqv eEv
  let Pcomm : Fin n → Fin n → MvPolynomial (Fin r' ⊕ Fin s) Ev := pcommPoly eqv eEv g0.val
  have hP_mem_all : ∀ i j : Fin n, ∀ k : ℕ,
      Pcomm i j ∈ Ideal.span (Set.range fE) +
        (Ideal.span (Set.range (X : Fin r' ⊕ Fin s → MvPolynomial (Fin r' ⊕ Fin s) Ev))) ^ (k + 1) := by
    intro i j k
    obtain ⟨_, _, hCk_ex⟩ := hNH (fun _ => 0) (fun _ => by rw [map_zero]; exact zero_le)
    have hP_zero_ij : ∀ (M : ℕ), M_safe ≤ M → ∀ (u : Fin r' → K),
        (∀ t, Valued.v (u t) ≤ WithZero.exp (-(M : ℤ))) →
        eval (Sum.elim (fun t => ι (u t)) (fun a => ι (vStar u a))) (pcommPoly eqv eEv g0.val i j) = 0 := by
      intro M hM u hu_le
      have hu_safe : max N0 Cv_tot ≤ M := by omega
      have hu_N0 : ∀ t, Valued.v (u t) ≤ WithZero.exp (-(N0 : ℤ)) := fun t =>
        (hu_le t).trans (WithZero.exp_le_exp.mpr (by omega))
      let xK : Fin m ⊕ Fin m → K := fun j0 => Sum.elim u (vStar u) (eqv.symm j0)
      let xE : Fin m ⊕ Fin m → Ev := fun j0 => ι (xK j0)
      have hxK_bd : ∀ j0 : Fin m ⊕ Fin m, Valued.v (xK j0) ≤ WithZero.exp (-(Mδ : ℤ)) := fun j0 => by
        dsimp [xK]
        cases eqv.symm j0 with
        | inl t => exact (hu_le t).trans (WithZero.exp_le_exp.mpr (by omega))
        | inr a => exact (hvStar_small u M hu_safe hu_le a).trans (WithZero.exp_le_exp.mpr (by omega))
      have hf_ev0 : ∀ b0 : Fin s, eval xE (MvPolynomial.map (inc.comp (algebraMap F B)) (f b0)) = 0 := by
        intro b0
        have h1 := (hNH u hu_N0).1 b0
        have h2 := congrArg ι h1; rw [map_zero] at h2
        have h3 : eval xE (MvPolynomial.map (inc.comp (algebraMap F B)) (f b0)) =
            eval (Sum.elim (fun t => ι (u t)) (fun a => ι (vStar u a))) (fE b0) := by
          dsimp [fE]; rw [eval_rename]
          exact congrArg (fun φ => eval φ (MvPolynomial.map (inc.comp (algebraMap F B)) (f b0)))
            (funext fun j0 => by dsimp [xE, xK]; cases eqv.symm j0 <;> rfl)
        rw [h3, ← hfK_map b0, eval_map,
          show ((fun t => ι (u t)) ⊕ᵥ fun a => ι (vStar u a)) = ι ∘ (u ⊕ᵥ vStar u) from
            funext fun q => by cases q <;> rfl]
        have heq := (hom_eval₂ (fK b0) (RingHom.id K) ι (u ⊕ᵥ vStar u)).symm
        rw [show ι.comp (RingHom.id K) = ι from rfl] at heq
        exact heq.trans h2
      have hQ_ev0 : ∀ q ∈ Q_F.map (MvPolynomial.map (algebraMap F B)),
          eval xE (MvPolynomial.map inc q) = 0 := by
        have hGgen_ev0 : ∀ h ∈ Ggen, eval xE (MvPolynomial.map inc (MvPolynomial.map (algebraMap F B) h)) = 0 := by
          intro h hh
          have hmul0 : eval xE (MvPolynomial.map inc (δh ⟨h, hh⟩ * MvPolynomial.map (algebraMap F B) h)) = 0 := by
            have hm := Ideal.mem_map_of_mem (MvPolynomial.map inc) (hδh_mem ⟨h, hh⟩)
            rw [Ideal.map_span] at hm
            have hsub : Ideal.span (MvPolynomial.map inc '' Set.range fun k => MvPolynomial.map (algebraMap F B) (f k)) ≤
                RingHom.ker (eval xE) :=
              Ideal.span_le.mpr fun _ hmem => by
                rcases hmem with ⟨_, ⟨b0, rfl⟩, rfl⟩
                simp only [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.map_map]
                exact hf_ev0 b0
            exact hsub hm
          rw [map_mul, map_mul] at hmul0
          exact (mul_eq_zero.mp hmul0).resolve_left (hMδ ⟨h, hh⟩ xK hxK_bd)
        intro q hq
        have hsub : (Q_F.map (MvPolynomial.map (algebraMap F B))).map (MvPolynomial.map inc) ≤
            RingHom.ker (eval xE) := by
          rw [hGgen, Ideal.map_span, Ideal.map_span]
          refine Ideal.span_le.mpr ?_
          rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩; exact hGgen_ev0 h hh
        exact hsub (Ideal.mem_map_of_mem _ hq)
      have hres := pcomm_eval_zero_of_Q_ev0 eqv inc e eEv φB φE (fun _ => rfl) hΦ_comm S
        (Q_F.map (MvPolynomial.map (algebraMap F B))) hmat_in hS_in xE hQ_ev0 g0.val
        (fun gU hgU_S hgU_eq => by
          have hgU_lc : gU.val ∈ lc := by rw [hgU_eq]; exact hmem_lc (fun k => xK (Sum.inl k))
          have hconj_mem : jv * gU * jv⁻¹ ∈ Hv := (hHv _).mpr ⟨
            (eqsSubgroup p n hS Ev).mul_mem ((eqsSubgroup p n hS Ev).mul_mem hjv hgU_S)
              ((eqsSubgroup p n hS Ev).inv_mem hjv),
            by
              change jv.inv * (jv.val * gU.val * jv.inv) * jv.val ∈ lc
              rw [← mul_assoc, ← mul_assoc, jv.inv_val, one_mul, mul_assoc, jv.inv_val, mul_one]
              exact hgU_lc⟩
          have hcent := congrArg (fun u : Hv => u.val.val)
            (Subgroup.mem_center_iff.mp a.property ⟨jv * gU * jv⁻¹, hconj_mem⟩)
          show (jv.inv * a.val.val.val * jv.val) * gU.val = gU.val * (jv.inv * a.val.val.val * jv.val)
          have hc' : jv.val * gU.val * jv.inv * a.val.val.val = a.val.val.val * (jv.val * gU.val * jv.inv) := hcent
          calc (jv.inv * a.val.val.val * jv.val) * gU.val
              = jv.inv * (a.val.val.val * (jv.val * gU.val * jv.inv)) * jv.val := by
                  simp [mul_assoc, jv.inv_val]
            _ = jv.inv * (jv.val * gU.val * jv.inv * a.val.val.val) * jv.val := by rw [← hc']
            _ = gU.val * (jv.inv * a.val.val.val * jv.val) := by
                  simp [mul_assoc, jv.inv_val]) i j
      exact (congrArg (fun φ => eval φ (pcommPoly eqv eEv g0.val i j))
        (funext fun q => by dsimp [xE, xK]; rw [eqv.symm_apply_apply]; cases q <;> rfl)).trans hres
    exact pcomm_mem_ideal_add_pow (Valued.v (R := K)) (Valued.v (R := Ev)) ι
      hγ_pos hγ_lt1 hι_bd harch π hπ_v hπ_ι eqv eEv g0.val fK fE hfK_map hfK0 hJ0K_unit
      vIter vStar hvIter1 hfvIter hCk_ex M_safe i j hP_zero_ij k
  -- Step 7: Apply comm_b_of_pcomm_mem!
  have hcomm_b : ∀ k : Fin m, Commute g0.val ((b k).map (ZMod.castHom (dvd_refl p) Ev)) :=
    comm_b_of_pcomm_mem inc ι eF hι_eF eqv eEv b S G hS hb_K1 J0 Q_F f fK fE
      hfK_map hfK0 (fun _ => rfl) hf_mem ΨB φB φE (fun _ => rfl) hΦ_comm hJ0_prime
      hJ0_eq_vn hJ0_van hQ_to_J0 hΨΦ_mem_J0 hΨ_ev1 g0.val hP_mem_all
  -- Step 8: Conclude via central_of_comm_G_eqs and central_torus_comm_of_eqs!
  obtain ⟨t0, hg0_T, ht0_D⟩ := central_of_comm_G_eqs p n r hS hmd b hb_K1 hb_span_all hg0_eqs hcomm_b
  have hcomm_jv : Commute jv.val (TcV.T w t0) :=
    central_torus_comm_of_eqs p n r hS hmd hjv ht0_D
  have ha_eq : a.val.val.val = TcV.T w t0 := by
    calc a.val.val.val = jv.val * g0.val * jv.inv := by
            change a.val.val.val = jv.val * (jv.inv * a.val.val.val * jv.val) * jv.inv
            simp [mul_assoc, jv.val_inv, jv.inv_val]
      _ = jv.val * TcV.T w t0 * jv.inv := by rw [hg0_T]
      _ = TcV.T w t0 * jv.val * jv.inv := by rw [hcomm_jv.eq]
      _ = TcV.T w t0 := by rw [mul_assoc, jv.val_inv, mul_one]
  refine ⟨t0, ha_eq, ht0_D, ?_⟩
  have hfix_a : a.val.val.val = jv.inv * a.val.val.val * jv.val := by
    rw [ha_eq, mul_assoc, ← hcomm_jv.eq, ← mul_assoc, jv.inv_val, one_mul]
  rw [hfix_a]
  exact ((hHv a.val.val).mp a.val.property).2

end LocalCenter

end ICCDL
end
end
