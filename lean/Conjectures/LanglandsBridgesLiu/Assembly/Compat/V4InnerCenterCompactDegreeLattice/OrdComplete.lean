-- Adapted from community proof Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.OrdComplete.
-- Source revision 53c4652e341906435b0aae45885bd5a229d2afa3, original SHA256 7c9b170c1f604e39babf6ba4e31664863d7e15010a5a612618ac07ee4e1a587f.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.Picard
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.EqsGroup
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity.Degree

noncomputable section
namespace ICCDL
open LB4Liuxiv LB4Liuxiv.FunctionFieldIdeleDivisor LB4Liuxiv.FunctionFieldPrincipalDegree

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
  let k : ℤ := LB4Liuxiv.DiscreteValuationOrder.ord v₂ (Units.mk0 y₂ hy₂_ne)
  have hk : g₂ ^ k = g₁ := by
    rw [← hy₂, show v₂ y₂ = v₂ (Units.mk0 y₂ hy₂_ne).val from rfl,
      ← LB4Liuxiv.DiscreteValuationOrder.pow_ord v₂ (Units.mk0 y₂ hy₂_ne)]
  obtain ⟨y₁, hy₁⟩ := hsurj₁ g₂
  have hy₁_ne : y₁ ≠ 0 := fun h0 => by rw [h0, map_zero] at hy₁; exact hpos₂.ne' hy₁.symm
  let l : ℤ := LB4Liuxiv.DiscreteValuationOrder.ord v₁ (Units.mk0 y₁ hy₁_ne)
  have hl : g₁ ^ l = g₂ := by
    rw [← hy₁, show v₁ y₁ = v₁ (Units.mk0 y₁ hy₁_ne).val from rfl,
      ← LB4Liuxiv.DiscreteValuationOrder.pow_ord v₁ (Units.mk0 y₁ hy₁_ne)]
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
          rw [show vOrd x = WithZero.exp (-LB4Liuxiv.DiscreteValuationOrder.ord vFv (Units.mk0 x hx)) from
            dif_neg hx] at h ⊢
          rw [WithZero.exp_lt_exp] at h; rw [WithZero.exp_le_exp]; omega
        calc vFv x ≤ gFv ^ (-(n - 1)) := (hord_g x (n - 1)).mp hle
          _ < gFv ^ (-n) := zpow_lt_zpow_right_of_lt_one₀ hgFv_pos hgFv_lt1 (by omega)
    · intro h
      by_contra hge; push Not at hge
      have hx : x ≠ 0 := fun hz => by simp [hz] at hge
      have hle : gFv ^ (-n) ≤ vFv x := by
        rw [show vOrd x = WithZero.exp (-LB4Liuxiv.DiscreteValuationOrder.ord vFv (Units.mk0 x hx)) from
          dif_neg hx] at hge
        rw [WithZero.exp_le_exp] at hge
        rw [show vFv x = vFv (Units.mk0 x hx).val from rfl,
          ← LB4Liuxiv.DiscreteValuationOrder.pow_ord vFv (Units.mk0 x hx)]
        exact zpow_le_zpow_right_of_le_one₀ hgFv_pos hgFv_lt1.le (by omega)
      exact h.not_ge hle
  have hπ0_ne : π0 ≠ 0 := fun h0 => by rw [h0, map_zero] at hπ0; exact hgFv_pos.ne' hπ0.symm
  have hord_π0 : LB4Liuxiv.DiscreteValuationOrder.ord vFv (Units.mk0 π0 hπ0_ne) = 1 := by
    apply (LB4Liuxiv.DiscreteValuationOrder.pow_strictAnti vFv).injective
    dsimp only; rw [LB4Liuxiv.DiscreteValuationOrder.pow_ord, zpow_one]; exact hπ0
  have hvπ0 : Valued.v (eqvK π0) = WithZero.exp (-1 : ℤ) := by
    have hEq : WithVal.equiv vOrd (eqvK π0) = π0 := (WithVal.equiv vOrd).apply_symm_apply _
    change vOrd (WithVal.equiv vOrd (eqvK π0)) = _
    rw [hEq, show vOrd π0 = WithZero.exp (-LB4Liuxiv.DiscreteValuationOrder.ord vFv (Units.mk0 π0 hπ0_ne)) from
      dif_neg hπ0_ne, hord_π0]
  have hex_pow_lt : ∀ {c : Γ}, 0 < c → ∃ n : ℤ, gFv ^ (-n) < c := fun {c} hc => by
    obtain ⟨y, hy⟩ := hsurj c
    have hy0 : y ≠ 0 := fun h0 => by rw [h0, map_zero] at hy; exact hc.ne' hy.symm
    let m : ℤ := LB4Liuxiv.DiscreteValuationOrder.ord vFv (Units.mk0 y hy0)
    refine ⟨-(m + 1), ?_⟩
    rw [neg_neg, ← hy, show vFv y = vFv (Units.mk0 y hy0).val from rfl,
      ← LB4Liuxiv.DiscreteValuationOrder.pow_ord vFv (Units.mk0 y hy0)]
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
    (πF : Fˣ) (hπF : LB4Liuxiv.DiscreteValuationOrder.ord v.valuation πF = 1)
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
    (LB4Liuxiv.DiscreteValuationOrder.ord_pos_iff v.valuation πF).mp (by omega)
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
      V.valuation (algebraMap F B y.val) = γ ^ LB4Liuxiv.DiscreteValuationOrder.ord v.valuation y := fun y => by
    let n : ℤ := LB4Liuxiv.DiscreteValuationOrder.ord v.valuation y
    have hunit_ord : LB4Liuxiv.DiscreteValuationOrder.ord v.valuation (y * πF⁻¹ ^ n) = 0 := by
      rw [LB4Liuxiv.DiscreteValuationOrder.ord_mul, LB4Liuxiv.DiscreteValuationOrder.ord_zpow,
        LB4Liuxiv.DiscreteValuationOrder.ord_inv, hπF]; omega
    have hu_le : v.valuation (y * πF⁻¹ ^ n).val ≤ 1 :=
      (LB4Liuxiv.DiscreteValuationOrder.ord_nonneg_iff _ _).mp (by omega)
    have hu_ge : v.valuation (y * πF⁻¹ ^ n)⁻¹.val ≤ 1 :=
      (LB4Liuxiv.DiscreteValuationOrder.ord_nonneg_iff _ _).mp (by
        rw [LB4Liuxiv.DiscreteValuationOrder.ord_inv]; omega)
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
    · have hm : -n ≤ LB4Liuxiv.DiscreteValuationOrder.ord v.valuation (Units.mk0 x hx0) := by
        rw [hgen, show v.valuation x = v.valuation (Units.mk0 x hx0).val from rfl,
          ← LB4Liuxiv.DiscreteValuationOrder.pow_ord v.valuation (Units.mk0 x hx0)] at hx
        exact (LB4Liuxiv.DiscreteValuationOrder.pow_strictAnti _).le_iff_ge.mp hx
      calc Valued.v (incF x) = V.valuation (algebraMap F B x) := hinc_v _
        _ = γ ^ LB4Liuxiv.DiscreteValuationOrder.ord v.valuation (Units.mk0 x hx0) := hpow_eq (Units.mk0 x hx0)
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
                LB4Liuxiv.DiscreteValuationOrder.ord v.valuation πF :=
              (LB4Liuxiv.DiscreteValuationOrder.pow_ord v.valuation πF).symm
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
  obtain ⟨πF, hπF⟩ := LB4Liuxiv.DiscreteValuationOrder.exists_order_one vP.valSubring.valuation
  have hπ0_eq : vFv (vP.toLocal πF.val) = gFv := by
    calc vFv (vP.toLocal πF.val)
        = vP.valSubring.valuation πF.val := vP.valuation_algebraMap πF.val
      _ = (Valuation.IsRankOneDiscrete.generator vP.valSubring.valuation : _) ^ (1 : ℤ) := by
          rw [← hπF]; exact (LB4Liuxiv.DiscreteValuationOrder.pow_ord vP.valSubring.valuation πF).symm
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
    have hord1 : LB4Liuxiv.DiscreteValuationOrder.ord vFv (Units.mk0 (vP.toLocal πF.val) hne) = 1 := by
      apply (LB4Liuxiv.DiscreteValuationOrder.pow_strictAnti vFv).injective
      dsimp only; rw [LB4Liuxiv.DiscreteValuationOrder.pow_ord, zpow_one]; exact hπ0_eq
    have hEq : WithVal.equiv vOrd π.val = vP.toLocal πF.val := (WithVal.equiv vOrd).apply_symm_apply _
    change vOrd (WithVal.equiv vOrd π.val) = _
    rw [hEq, show vOrd (vP.toLocal πF.val) =
      WithZero.exp (-LB4Liuxiv.DiscreteValuationOrder.ord vFv (Units.mk0 _ hne)) from dif_neg hne, hord1]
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
