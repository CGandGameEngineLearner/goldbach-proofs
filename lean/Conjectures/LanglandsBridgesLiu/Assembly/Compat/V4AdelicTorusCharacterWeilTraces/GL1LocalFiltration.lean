-- Adapted from community proof Conjectures.LanglandsBridges.V4AdelicTorusCharacterWeilTraces.GL1LocalFiltration.
-- Source revision 320bd10fe89b69df796163865f1c9823acce835a, original SHA256 e11501b234df0d3806e8f15570f564c7e23f05f532b1414585403bb3f4264f18.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity.Degree
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4AdelicTorusCharacterWeilTraces.GL1PicardAndSUnits

/-!
Local congruence subgroup filtration, closedness of `m`-th powers in `L_vˣ`, and
exact local quotient cardinalities:
- Characteristic `p`: `|L_vˣ / ((L_vˣ)^p · U_{v, p * kv + 1})| = p * (|k|^deg(v))^((p - 1) * kv)`
- Kummer `ℓ ≠ p` (`ℓ ∣ |kˣ|`): `U_1 ≤ (L_vˣ)^ℓ` and `|L_vˣ / (L_vˣ)^ℓ| = ℓ ^ 2`.
-/

namespace GL1LocalFiltration
noncomputable section

open Filter Topology
open LB4Liuxiv
open LB4Liuxiv.DiscreteValuationOrder
open LB4Liuxiv.FunctionFieldWeakApproximation
open LB4Liuxiv.FunctionFieldIdeleTopology
open LB4Liuxiv.FunctionFieldIdeleDivisor
open GL1PicardAndSUnits

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]

section Helpers

theorem mem_localUnits_iff_val (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F)
    (u : v.localFieldˣ) : u ∈ localUnits v ↔ Valued.v u.val = 1 := by
  have := v.localValuation_discrete h
  rw [← ordAt_eq_zero_iff h v u]
  exact ord_eq_zero_iff (valuationAt v) u

theorem val_eq_zpow_ordAt (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F)
    (u : v.localFieldˣ) :
    Valued.v u.val = (Valued.v (uniformizerAt h v).val) ^ (ordAt h v u) := by
  have := v.localValuation_discrete h
  have hg := pow_ord (valuationAt v) u
  have hϖ_gen := (ordAt_eq_one_iff h v (uniformizerAt h v)).mp (ordAt_uniformizerAt h v)
  rw [Valuation.IsUniformizer.iff] at hϖ_gen
  change (valuationAt v) u.val = _
  rw [← hg, ← hϖ_gen]
  rfl

theorem val_uniformizerAt_lt_one (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F) :
    Valued.v (uniformizerAt h v).val < 1 :=
  (ordAt_pos_iff h v (uniformizerAt h v)).mp (by rw [ordAt_uniformizerAt]; omega)

theorem val_uniformizerAt_ne_zero (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F) :
    Valued.v (uniformizerAt h v).val ≠ 0 :=
  (map_ne_zero _).mpr (uniformizerAt h v).ne_zero

theorem ordAt_inv_eq (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F)
    (u : v.localFieldˣ) : ordAt h v u⁻¹ = -ordAt h v u := by
  have := v.localValuation_discrete h
  exact ord_inv (valuationAt v) u

theorem val_div_le_iff {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {a b c : Γ₀} (hb : b ≠ 0) : a / b ≤ c ↔ a ≤ c * b := by
  rw [div_eq_mul_inv]
  constructor
  · intro h
    calc a = a * b⁻¹ * b := by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one]
      _ ≤ c * b := mul_le_mul_of_nonneg_right h zero_le
  · intro h
    calc a * b⁻¹ ≤ (c * b) * b⁻¹ := mul_le_mul_of_nonneg_right h zero_le
      _ = c := by rw [mul_assoc, mul_inv_cancel₀ hb, mul_one]

theorem val_lt_one_iff_le_unif (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F)
    (x : v.localField) :
    Valued.v x < 1 ↔ Valued.v x ≤ Valued.v (uniformizerAt h v).val := by
  have hϖ_lt := val_uniformizerAt_lt_one h v
  have hϖ_ne := val_uniformizerAt_ne_zero h v
  constructor
  · intro hlt
    by_cases hx : x = 0
    · simp [hx]
    · let u : v.localFieldˣ := Units.mk0 x hx
      have hpos : 0 < ordAt h v u := (ordAt_pos_iff h v u).mpr hlt
      change Valued.v u.val ≤ Valued.v (uniformizerAt h v).val
      rw [val_eq_zpow_ordAt h v u]
      conv_rhs => rw [← zpow_one (Valued.v (uniformizerAt h v).val)]
      exact (zpow_right_strictAnti₀ (zero_lt_iff.mpr hϖ_ne) hϖ_lt).antitone (show (1 : ℤ) ≤ ordAt h v u by omega)
  · intro hle
    exact hle.trans_lt hϖ_lt

theorem exists_unif_pow_lt_restrict (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F)
    (γ : (Valued.v (R := v.localField)).ValueGroup₀ˣ) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : v.localField,
      Valued.v x ≤ (Valued.v (uniformizerAt h v).val) ^ N →
        Valued.v.restrict x < γ.val := by
  have := v.localValuation_discrete h
  let emb_γ : v.valSubring.ValueGroup := MonoidWithZeroHom.ValueGroup₀.embedding γ.val
  have hemb_ne : emb_γ ≠ 0 := by
    have hpos : (0 : (Valued.v (R := v.localField)).ValueGroup₀) < γ.val := zero_lt_iff.mpr γ.ne_zero
    have hlt : MonoidWithZeroHom.ValueGroup₀.embedding (0 : (Valued.v (R := v.localField)).ValueGroup₀) <
        MonoidWithZeroHom.ValueGroup₀.embedding γ.val :=
      MonoidWithZeroHom.ValueGroup₀.embedding_strictMono hpos
    rw [map_zero] at hlt
    exact hlt.ne'
  obtain ⟨xγ, hxγ⟩ := v.localValuation_surjective emb_γ
  have hxγ0 : xγ ≠ 0 := fun h0 => hemb_ne (by rw [← hxγ, h0, map_zero])
  let N : ℕ := (ordAt h v (Units.mk0 xγ hxγ0)).toNat + 1
  refine ⟨N, Nat.succ_pos _, fun x hx => ?_⟩
  rw [Valuation.restrict_lt_iff_lt_embedding]
  refine hx.trans_lt ?_
  change (Valued.v (uniformizerAt h v).val) ^ N < emb_γ
  rw [← hxγ]
  change (Valued.v (uniformizerAt h v).val) ^ N < Valued.v (Units.mk0 xγ hxγ0).val
  rw [val_eq_zpow_ordAt h v (Units.mk0 xγ hxγ0), ← zpow_natCast]
  have h1 := Int.self_le_toNat (ordAt h v (Units.mk0 xγ hxγ0))
  exact zpow_right_strictAnti₀ (zero_lt_iff.mpr (val_uniformizerAt_ne_zero h v))
    (val_uniformizerAt_lt_one h v) (by simp only [N, Nat.cast_add, Nat.cast_one]; omega)

theorem quotient_tower_card {G : Type*} [CommGroup G] {H K : Subgroup G} (hHK : H ≤ K) :
    Nat.card (G ⧸ H) = Nat.card (G ⧸ K) * Nat.card (K ⧸ H.subgroupOf K) := by
  let f : (G ⧸ H) →* (G ⧸ K) := QuotientGroup.map H K (MonoidHom.id _) (by simpa using hHK)
  have hf_surj : Function.Surjective f := fun q => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K q
    exact ⟨QuotientGroup.mk' H x, rfl⟩
  have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv] at hcard
  let g : K →* f.ker :=
    { toFun := fun x => ⟨QuotientGroup.mk' H x.val, by
        change QuotientGroup.mk' K x.val = 1
        exact (QuotientGroup.eq_one_iff _).mpr x.property⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _) }
  have hg_surj : Function.Surjective g := by
    rintro ⟨q, hq⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H q
    exact ⟨⟨x, (QuotientGroup.eq_one_iff _).mp hq⟩, rfl⟩
  have hg_ker : g.ker = H.subgroupOf K := by
    ext ⟨x, hx⟩
    change g ⟨x, hx⟩ = 1 ↔ x ∈ H
    rw [Subtype.ext_iff]
    change QuotientGroup.mk' H x = 1 ↔ x ∈ H
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  let eqvK := (QuotientGroup.quotientMulEquivOfEq hg_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective g hg_surj)
  rw [hcard, ← Nat.card_congr eqvK.toEquiv]

theorem quotient_sup_card {G : Type*} [CommGroup G] (A B : Subgroup G) :
    Nat.card ((A ⊔ B : Subgroup G) ⧸ B.subgroupOf (A ⊔ B)) =
      Nat.card (A ⧸ (A ⊓ B).subgroupOf A) := by
  let φ : A →* ((A ⊔ B : Subgroup G) ⧸ B.subgroupOf (A ⊔ B)) :=
    (QuotientGroup.mk' _).comp (Subgroup.inclusion le_sup_left)
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk'_surjective _ q
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.mp hx
    refine ⟨⟨a, ha⟩, ?_⟩
    change QuotientGroup.mk' (B.subgroupOf (A ⊔ B)) ⟨a, Subgroup.mem_sup_left ha⟩ =
      QuotientGroup.mk' (B.subgroupOf (A ⊔ B)) ⟨a * b, hx⟩
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    change (⟨a, Subgroup.mem_sup_left ha⟩ : (A ⊔ B : Subgroup G))⁻¹ * ⟨a * b, hx⟩ ∈ B.subgroupOf (A ⊔ B)
    simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, InvMemClass.coe_inv, inv_mul_cancel_left]
    exact hb
  have hker : φ.ker = (A ⊓ B).subgroupOf A := by
    ext ⟨a, ha⟩
    change QuotientGroup.mk' (B.subgroupOf (A ⊔ B)) ⟨a, Subgroup.mem_sup_left ha⟩ = 1 ↔ a ∈ A ⊓ B
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact ⟨fun hb => ⟨ha, hb⟩, fun hab => hab.2⟩
  let eqv := (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
  exact (Nat.card_congr eqv.toEquiv).symm

end Helpers

section CongruenceSubgroups

/-- Congruence subgroup `U_n` of `v.localFieldˣ`: `localUnits v` for `n = 0`, and
`{u | Valued.v (u - 1) ≤ Valued.v ϖ ^ n}` for `n ≥ 1`. -/
def congSubgroup (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F) (n : ℕ) :
    Subgroup v.localFieldˣ where
  carrier := {u : v.localFieldˣ | u ∈ localUnits v ∧
    ∀ _ : 0 < n, Valued.v (u.val - 1) ≤ (Valued.v (uniformizerAt h v).val) ^ n}
  one_mem' := ⟨(localUnits v).one_mem, fun _ => by simp⟩
  mul_mem' {a b} ha hb := by
    refine ⟨(localUnits v).mul_mem ha.1 hb.1, fun hn => ?_⟩
    have hdecomp : (a * b).val - 1 = (a.val - 1) * b.val + (b.val - 1) := by
      rw [Units.val_mul]; ring
    rw [hdecomp]
    refine (Valued.v.map_add _ _).trans (max_le ?_ (hb.2 hn))
    rw [map_mul, (mem_localUnits_iff_val h v b).mp hb.1, mul_one]
    exact ha.2 hn
  inv_mem' {a} ha := by
    refine ⟨(localUnits v).inv_mem ha.1, fun hn => ?_⟩
    have hdecomp : (a⁻¹).val - 1 = -(a.val - 1) * (a⁻¹).val := by
      have : a.val * (a⁻¹).val = 1 := a.mul_inv
      linear_combination this
    rw [hdecomp, map_mul, Valuation.map_neg,
      (mem_localUnits_iff_val h v a⁻¹).mp ((localUnits v).inv_mem ha.1), mul_one]
    exact ha.2 hn

theorem congSubgroup_anti (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F)
    {m n : ℕ} (hmn : m ≤ n) : congSubgroup h v n ≤ congSubgroup h v m := by
  intro u hu
  refine ⟨hu.1, fun hm => ?_⟩
  exact (hu.2 (lt_of_lt_of_le hm hmn)).trans
    (pow_le_pow_of_le_one zero_le (val_uniformizerAt_lt_one h v).le hmn)

theorem congSubgroup_open (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F) (n : ℕ) :
    IsOpen (congSubgroup h v n : Set v.localFieldˣ) := by
  by_cases hn : n = 0
  · subst hn
    have heq : (congSubgroup h v 0 : Set v.localFieldˣ) = (localUnits v : Set v.localFieldˣ) := by
      ext u; simp [congSubgroup]
    rw [heq]
    exact localUnits_open v
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let ϖ := uniformizerAt h v
    let c : v.localField := (ϖ ^ n).val
    have hvc : Valued.v c = Valued.v ϖ.val ^ n := by
      simp [c, Units.val_pow_eq_pow_val, map_pow]
    have hg_ne : Valued.v ϖ.val ^ n ≠ 0 := pow_ne_zero n (val_uniformizerAt_ne_zero h v)
    have hball : IsOpen {x : v.localField | Valued.v (x - 1) ≤ Valued.v ϖ.val ^ n} := by
      have heq : {x : v.localField | Valued.v (x - 1) ≤ Valued.v ϖ.val ^ n} =
          (fun x => (x - 1) / c) ⁻¹' (v.localIntegers : Set v.localField) := by
        ext x
        change Valued.v (x - 1) ≤ Valued.v ϖ.val ^ n ↔ Valued.v ((x - 1) / c) ≤ 1
        rw [map_div₀, hvc, val_div_le_iff hg_ne, one_mul]
      rw [heq]
      exact v.localIntegers_open.preimage ((continuous_id.sub continuous_const).div_const c)
    have heq : (congSubgroup h v n : Set v.localFieldˣ) =
        (localUnits v : Set v.localFieldˣ) ∩
          (Units.val ⁻¹' {x : v.localField | Valued.v (x - 1) ≤ Valued.v ϖ.val ^ n}) := by
      ext u; simp [congSubgroup, hn_pos, ϖ]
    rw [heq]
    exact (localUnits_open v).inter (hball.preimage Units.continuous_val)

/-- Every open neighborhood of `1` in `v.localFieldˣ` contains `congSubgroup h v n`
for some `n ≥ 1`. -/
theorem exists_congSubgroup_le (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F)
    {U : Set v.localFieldˣ} (hU : IsOpen U) (h1 : (1 : v.localFieldˣ) ∈ U) :
    ∃ n : ℕ, 0 < n ∧ (congSubgroup h v n : Set v.localFieldˣ) ⊆ U := by
  have hopen : IsOpen (Units.val '' U) := (open_units v).isOpenMap U hU
  have hmem0 : (fun x : v.localField => x + 1) ⁻¹' (Units.val '' U) ∈ 𝓝 (0 : v.localField) :=
    (hopen.preimage (continuous_id.add continuous_const)).mem_nhds
      (show (0 : v.localField) + 1 ∈ Units.val '' U by rw [zero_add]; exact ⟨1, h1, rfl⟩)
  rw [(Valued.hasBasis_nhds_zero v.localField v.valSubring.ValueGroup).mem_iff] at hmem0
  obtain ⟨γ, _, hγ⟩ := hmem0
  obtain ⟨n, hn, hlt_γ⟩ := exists_unif_pow_lt_restrict h v γ
  refine ⟨n, hn, fun u hu => ?_⟩
  have hmem : u.val - 1 ∈ (fun x : v.localField => x + 1) ⁻¹' (Units.val '' U) :=
    hγ (hlt_γ (u.val - 1) (hu.2 hn))
  rcases hmem with ⟨w, hwU, hweq⟩
  have heq : w = u := Units.ext (by simpa using hweq)
  exact heq ▸ hwU

/-- For `n ≥ 1`, `congSubgroup h v n / congSubgroup h v (n + 1) ≃+ v.localResidueField`,
so its cardinality is `Nat.card k ^ v.degree`. -/
theorem congSubgroup_step_card (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F)
    {n : ℕ} (hn : 0 < n) :
    Nat.card (congSubgroup h v n ⧸ (congSubgroup h v (n + 1)).subgroupOf (congSubgroup h v n)) =
      Nat.card k ^ v.degree := by
  classical
  let ϖ := uniformizerAt h v
  have hϖ_ne := val_uniformizerAt_ne_zero h v
  have hϖ_lt := val_uniformizerAt_lt_one h v
  let φ : congSubgroup h v n →* Multiplicative v.localResidueField :=
    { toFun := fun u => Multiplicative.ofAdd (IsLocalRing.residue v.localIntegers
        ⟨(u.val.val - 1) / (ϖ ^ n).val, by
          change Valued.v ((u.val.val - 1) / (ϖ ^ n).val) ≤ 1
          rw [map_div₀, Units.val_pow_eq_pow_val, map_pow, val_div_le_iff (pow_ne_zero n hϖ_ne), one_mul]
          exact u.property.2 hn⟩)
      map_one' := by
        apply Multiplicative.toAdd.injective
        change IsLocalRing.residue v.localIntegers ⟨((1 : v.localField) - 1) / (ϖ ^ n).val, _⟩ = 0
        have h0 : (⟨((1 : v.localField) - 1) / (ϖ ^ n).val, by
            change Valued.v (((1 : v.localField) - 1) / (ϖ ^ n).val) ≤ 1; simp⟩ : v.localIntegers) = 0 :=
          Subtype.ext (by simp)
        rw [h0, map_zero]
      map_mul' := fun u₁ u₂ => by
        apply Multiplicative.toAdd.injective
        rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
        apply sub_eq_zero.mp
        rw [← RingHom.map_add (IsLocalRing.residue v.localIntegers),
          ← RingHom.map_sub (IsLocalRing.residue v.localIntegers)]
        apply (IsLocalRing.residue_eq_zero_iff _).mpr
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
          Valuation.Integer.not_isUnit_iff_valuation_lt_one]
        change Valued.v (((u₁.val.val * u₂.val.val - 1) / (ϖ ^ n).val) -
          ((u₁.val.val - 1) / (ϖ ^ n).val + (u₂.val.val - 1) / (ϖ ^ n).val)) < 1
        have hdiff : ((u₁.val.val * u₂.val.val - 1) / (ϖ ^ n).val) -
            ((u₁.val.val - 1) / (ϖ ^ n).val + (u₂.val.val - 1) / (ϖ ^ n).val) =
            (u₁.val.val - 1) * ((u₂.val.val - 1) / (ϖ ^ n).val) := by ring
        rw [hdiff, map_mul]
        have h1 : Valued.v (u₁.val.val - 1) < 1 :=
          (u₁.property.2 hn).trans_lt (pow_lt_one₀ zero_le hϖ_lt hn.ne')
        have h2 : Valued.v ((u₂.val.val - 1) / (ϖ ^ n).val) ≤ 1 := by
          rw [map_div₀, Units.val_pow_eq_pow_val, map_pow, val_div_le_iff (pow_ne_zero n hϖ_ne), one_mul]
          exact u₂.property.2 hn
        exact (mul_le_of_le_one_right zero_le h2).trans_lt h1 }
  have hφ_surj : Function.Surjective φ := by
    intro y
    obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective (Multiplicative.toAdd y)
    have hlt : Valued.v (a.val * (ϖ ^ n).val) < 1 := by
      rw [map_mul, Units.val_pow_eq_pow_val, map_pow]
      exact (mul_le_of_le_one_left zero_le a.property).trans_lt (pow_lt_one₀ zero_le hϖ_lt hn.ne')
    have hu_val : Valued.v (1 + a.val * (ϖ ^ n).val) = 1 := by
      rw [add_comm, Valued.v.map_add_eq_of_lt_right (by simpa using hlt), map_one]
    have hu_ne : 1 + a.val * (ϖ ^ n).val ≠ 0 := fun h0 => zero_ne_one (by rw [← hu_val, h0, map_zero])
    let u : v.localFieldˣ := Units.mk0 (1 + a.val * (ϖ ^ n).val) hu_ne
    have hu_mem : u ∈ congSubgroup h v n :=
      ⟨(mem_localUnits_iff_val h v u).mpr hu_val, fun _ => by
        change Valued.v ((1 + a.val * (ϖ ^ n).val) - 1) ≤ Valued.v ϖ.val ^ n
        rw [add_sub_cancel_left, map_mul, Units.val_pow_eq_pow_val, map_pow]
        exact mul_le_of_le_one_left zero_le a.property⟩
    refine ⟨⟨u, hu_mem⟩, ?_⟩
    apply Multiplicative.toAdd.injective
    change IsLocalRing.residue v.localIntegers ⟨((1 + a.val * (ϖ ^ n).val) - 1) / (ϖ ^ n).val, _⟩ =
      Multiplicative.toAdd y
    rw [← ha]
    congr 1
    apply Subtype.ext
    change ((1 + a.val * (ϖ ^ n).val) - 1) / (ϖ ^ n).val = a.val
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (ϖ ^ n).ne_zero]
  have hφ_ker : φ.ker = (congSubgroup h v (n + 1)).subgroupOf (congSubgroup h v n) := by
    ext u
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, φ, MonoidHom.coe_mk, OneHom.coe_mk]
    change Multiplicative.ofAdd (IsLocalRing.residue v.localIntegers _) = 1 ↔ u.val ∈ congSubgroup h v (n + 1)
    rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_ofAdd, toAdd_one,
      IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    change Valued.v ((u.val.val - 1) / (ϖ ^ n).val) < 1 ↔
      u.val ∈ localUnits v ∧ ∀ _ : 0 < n + 1, Valued.v (u.val.val - 1) ≤ Valued.v ϖ.val ^ (n + 1)
    have hlt_iff : Valued.v ((u.val.val - 1) / (ϖ ^ n).val) < 1 ↔
        Valued.v (u.val.val - 1) ≤ Valued.v ϖ.val ^ (n + 1) := by
      rw [val_lt_one_iff_le_unif h v, map_div₀, Units.val_pow_eq_pow_val, map_pow,
        val_div_le_iff (pow_ne_zero n hϖ_ne), ← pow_succ']
    rw [hlt_iff]
    exact ⟨fun hle => ⟨u.property.1, fun _ => hle⟩, fun h' => h'.2 (Nat.succ_pos n)⟩
  let eqv := (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
  rw [Nat.card_congr eqv.toEquiv, Nat.card_congr Multiplicative.toAdd]
  exact v.localResidueField_card h

/-- `(L_vˣ)^m` is closed in `L_vˣ` for every `m > 0`. -/
theorem local_pows_isClosed (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F)
    {m : ℕ} (hm : 0 < m) :
    IsClosed ((powMonoidHom m : v.localFieldˣ →* v.localFieldˣ).range : Set v.localFieldˣ) := by
  have hcomp : IsCompact (localUnits v : Set v.localFieldˣ) := localUnits_compact h v
  let ϖ := uniformizerAt h v
  have hpow_closed : IsClosed ((fun u : v.localFieldˣ => u ^ m) '' (localUnits v : Set v.localFieldˣ)) :=
    (hcomp.image (continuous_pow m)).isClosed
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  let ord_x := ordAt h v x
  let C := {y : v.localFieldˣ | ordAt h v y = ord_x}
  have hC_open : IsOpen C := by
    have heq : C = (fun y => y * x⁻¹) ⁻¹' (localUnits v : Set v.localFieldˣ) := by
      ext y
      change ordAt h v y = ord_x ↔ y * x⁻¹ ∈ localUnits v
      rw [← ordAt_eq_zero_iff h v, ordAt_mul, ordAt_inv_eq h v]
      omega
    rw [heq]
    exact (localUnits_open v).preimage (continuous_id.mul continuous_const)
  by_cases hdvd : (m : ℤ) ∣ ord_x
  · obtain ⟨q, hq⟩ := hdvd
    let U := C ∩ ((fun y => y * ϖ ^ (-ord_x)) ⁻¹'
      ((fun u : v.localFieldˣ => u ^ m) '' (localUnits v : Set v.localFieldˣ))ᶜ)
    refine ⟨U, ?_, hC_open.inter (hpow_closed.isOpen_compl.preimage (continuous_id.mul continuous_const)),
      ⟨rfl, ?_⟩⟩
    · rintro y ⟨hyC, hyU⟩ ⟨z, rfl⟩
      apply hyU
      have hord_z : ordAt h v z = q := by
        have h1 : ordAt h v (z ^ m) = ord_x := hyC
        rw [← zpow_natCast, ordAt_zpow, hq] at h1
        exact mul_left_cancel₀ (by exact_mod_cast hm.ne') h1
      refine ⟨z * ϖ ^ (-q), ?_, ?_⟩
      · change z * ϖ ^ (-q) ∈ localUnits v
        rw [← ordAt_eq_zero_iff h v, ordAt_mul, ordAt_zpow, ordAt_uniformizerAt, hord_z]
        ring
      · change (z * ϖ ^ (-q)) ^ m = (powMonoidHom m z) * ϖ ^ (-ord_x)
        rw [powMonoidHom_apply, mul_pow]
        congr 1
        rw [← zpow_natCast, ← zpow_mul, mul_comm (-q), mul_neg, ← hq]
    · intro hmem
      apply hx
      rcases hmem with ⟨u, _, hu⟩
      dsimp only at hu
      refine ⟨u * ϖ ^ q, ?_⟩
      change (u * ϖ ^ q) ^ m = x
      rw [mul_pow, hu, ← zpow_natCast, ← zpow_mul, mul_comm q, ← hq, mul_assoc, ← zpow_add,
        neg_add_cancel, zpow_zero, mul_one]
  · refine ⟨C, ?_, hC_open, rfl⟩
    rintro y hy ⟨z, rfl⟩
    apply hdvd
    refine ⟨ordAt h v z, ?_⟩
    have h1 : ordAt h v (z ^ m) = ord_x := hy
    rw [← zpow_natCast, ordAt_zpow] at h1
    exact h1.symm

end CongruenceSubgroups

section LocalCardinalities

/-- Exact local cardinality in characteristic `p`:
`|L_vˣ / ((L_vˣ)^p · U_{v, p * kv + 1})| = p * (Nat.card k ^ v.degree) ^ ((p - 1) * kv)`. -/
theorem local_p_quotient_card (h : IsGlobalFunctionField k F)
    {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (v : GlobalFunctionFieldPlace k F) (kv : ℕ) :
    Nat.card (v.localFieldˣ ⧸
      ((powMonoidHom p : v.localFieldˣ →* v.localFieldˣ).range ⊔
        congSubgroup h v (p * kv + 1))) =
      p * (Nat.card k ^ v.degree) ^ ((p - 1) * kv) := by
  classical
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have : CharP v.localField p :=
    charP_of_injective_algebraMap (algebraMap F v.localField).injective p
  let ϖ := uniformizerAt h v
  have hϖ_ne := val_uniformizerAt_ne_zero h v
  have hϖ_lt := val_uniformizerAt_lt_one h v
  let P : Subgroup v.localFieldˣ := (powMonoidHom p : v.localFieldˣ →* v.localFieldˣ).range
  let U : ℕ → Subgroup v.localFieldˣ := congSubgroup h v
  let K : Subgroup v.localFieldˣ := P ⊔ U (p * kv + 1)
  have hU_le_O (n : ℕ) : U n ≤ localUnits v := fun u hu => hu.1
  -- Step 1: `|L_vˣ / (localUnits v ⊔ K)| = p` via `ordAt mod p`.
  let ordMod : v.localFieldˣ →* Multiplicative (ZMod p) :=
    { toFun := fun x => Multiplicative.ofAdd ((ordAt h v x : ℤ) : ZMod p)
      map_one' := by simp [ordAt_one]
      map_mul' := fun x y => by simp [ordAt_mul] }
  have hord_surj : Function.Surjective ordMod := by
    intro y
    refine ⟨ϖ ^ (Multiplicative.toAdd y).val, ?_⟩
    apply Multiplicative.toAdd.injective
    have : NeZero p := ⟨hp.out.ne_zero⟩
    simp [ordMod, ← zpow_natCast, ordAt_zpow, ϖ, ordAt_uniformizerAt]
  have hord_ker : ordMod.ker = localUnits v ⊔ K := by
    ext x
    simp only [MonoidHom.mem_ker, ordMod, MonoidHom.coe_mk, OneHom.coe_mk]
    constructor
    · intro hx
      have hdvd : (p : ℤ) ∣ ordAt h v x := by
        have h1 := congrArg Multiplicative.toAdd hx
        simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using h1
      obtain ⟨q, hq⟩ := hdvd
      have hu : x * (ϖ ^ q)⁻¹ ^ p ∈ localUnits v := by
        rw [← ordAt_eq_zero_iff h v, ordAt_mul, ← zpow_natCast,
          ordAt_zpow, ordAt_inv_eq h v, ordAt_zpow, ordAt_uniformizerAt, hq]
        ring
      have hdecomp : x = (x * (ϖ ^ q)⁻¹ ^ p) * (ϖ ^ q) ^ p := by group
      rw [hdecomp]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hu)
        (Subgroup.mem_sup_right (Subgroup.mem_sup_left ⟨ϖ ^ q, rfl⟩))
    · intro hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.mp hx
      obtain ⟨_, ⟨w, rfl⟩, c, hc, rfl⟩ := Subgroup.mem_sup.mp hb
      apply Multiplicative.toAdd.injective
      rw [toAdd_ofAdd, toAdd_one, ordAt_mul, ordAt_mul,
        (ordAt_eq_zero_iff h v a).mpr ha, (ordAt_eq_zero_iff h v c).mpr hc.1,
        powMonoidHom_apply, ← zpow_natCast, ordAt_zpow]
      simp
  have hstep1 : Nat.card (v.localFieldˣ ⧸ (localUnits v ⊔ K)) = p := by
    let eqv := (QuotientGroup.quotientMulEquivOfEq hord_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective ordMod hord_surj)
    have : NeZero p := ⟨hp.out.ne_zero⟩
    rw [Nat.card_congr eqv.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  -- Step 2: `localUnits v ⊔ K = U 1 ⊔ K` (residue Frobenius is surjective!).
  have hO_eq : localUnits v ⊔ K = U 1 ⊔ K := by
    apply le_antisymm _ (sup_le_sup_right (hU_le_O 1) K)
    refine sup_le ?_ le_sup_right
    intro u hu
    have hu1 : Valued.v u.val = 1 := (mem_localUnits_iff_val h v u).mp hu
    let r : v.localResidueField := IsLocalRing.residue v.localIntegers ⟨u.val, hu1.le⟩
    have : Finite k := h.1
    have : Finite v.localResidueField := v.localResidueField_finite h
    have : CharP v.localResidueField p :=
      charP_of_injective_algebraMap (algebraMap k v.localResidueField).injective p
    have hsurj_frob : Function.Surjective (frobenius v.localResidueField p) :=
      Finite.injective_iff_surjective.mp (frobenius_inj v.localResidueField p)
    obtain ⟨s, hs⟩ := hsurj_frob r
    obtain ⟨b, hb⟩ := IsLocalRing.residue_surjective s
    have hb_unit : Valued.v b.val = 1 := by
      by_contra hne
      have hlt : Valued.v b.val < 1 := lt_of_le_of_ne b.property hne
      have hs0 : s = 0 := by
        rw [← hb]
        exact (IsLocalRing.residue_eq_zero_iff _).mpr
          ((IsLocalRing.mem_maximalIdeal _).mpr ((mem_nonunits_iff).mpr
            (Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr hlt)))
      have hr0 : r = 0 := by rw [← hs, hs0, map_zero]
      have hu_lt : Valued.v u.val < 1 :=
        Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp
          (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp
            ((IsLocalRing.residue_eq_zero_iff _).mp hr0)))
      exact hu_lt.ne hu1
    have hb_ne : b.val ≠ 0 := fun h0 => zero_ne_one (by rw [← hb_unit, h0, map_zero])
    let b_u : v.localFieldˣ := Units.mk0 b.val hb_ne
    have hb_mem : b_u ∈ localUnits v := (mem_localUnits_iff_val h v b_u).mpr hb_unit
    have hquot_U1 : u * (b_u ^ p)⁻¹ ∈ U 1 := by
      refine ⟨(localUnits v).mul_mem hu ((localUnits v).inv_mem ((localUnits v).pow_mem hb_mem p)),
        fun _ => ?_⟩
      have hdiff : (u * (b_u ^ p)⁻¹).val - 1 = (u.val - b.val ^ p) * ((b_u ^ p)⁻¹).val := by
        have h1 : b.val ^ p * ((b_u ^ p)⁻¹).val = 1 := (b_u ^ p).mul_inv
        rw [Units.val_mul]
        linear_combination h1
      rw [hdiff, map_mul, (mem_localUnits_iff_val h v _).mp ((localUnits v).inv_mem ((localUnits v).pow_mem hb_mem p)),
        mul_one, pow_one, ← val_lt_one_iff_le_unif h v]
      have hres0 : IsLocalRing.residue v.localIntegers (⟨u.val, hu1.le⟩ - b ^ p) = 0 := by
        rw [map_sub, map_pow, hb]
        change r - (frobenius v.localResidueField p) s = 0
        rw [hs, sub_self]
      exact Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp
        (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp
          ((IsLocalRing.residue_eq_zero_iff _).mp hres0)))
    have hdecomp : u = (u * (b_u ^ p)⁻¹) * b_u ^ p := by group
    rw [hdecomp]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hquot_U1)
      (Subgroup.mem_sup_right (Subgroup.mem_sup_left ⟨b_u, rfl⟩))
  -- Step 3: Telescope `H n := U n ⊔ K` from `n = 1` to `p * kv + 1`.
  let H : ℕ → Subgroup v.localFieldˣ := fun n => U n ⊔ K
  have hH_anti {m n : ℕ} (hmn : m ≤ n) : H n ≤ H m :=
    sup_le_sup_right (congSubgroup_anti h v hmn) K
  have hH_step (n : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ p * kv) :
      Nat.card (H n ⧸ (H (n + 1)).subgroupOf (H n)) =
        if p ∣ n then 1 else Nat.card k ^ v.degree := by
    have hU_le : U (p * kv + 1) ≤ U (n + 1) := congSubgroup_anti h v (by omega)
    split_ifs with hdvd
    · obtain ⟨j, rfl⟩ := hdvd
      have hj : 0 < j := by
        by_contra h0; push Not at h0; interval_cases j; simp at hn1
      have heqH : H (p * j) = H (p * j + 1) := by
        apply le_antisymm _ (hH_anti (Nat.le_succ _))
        refine sup_le ?_ le_sup_right
        intro u hu
        let a_el : v.localIntegers := ⟨(u.val - 1) / (ϖ ^ (p * j)).val, by
          change Valued.v ((u.val - 1) / (ϖ ^ (p * j)).val) ≤ 1
          rw [map_div₀, Units.val_pow_eq_pow_val, map_pow, val_div_le_iff (pow_ne_zero _ hϖ_ne), one_mul]
          exact hu.2 hn1⟩
        have : Finite k := h.1
        have : Finite v.localResidueField := v.localResidueField_finite h
        have : CharP v.localResidueField p :=
          charP_of_injective_algebraMap (algebraMap k v.localResidueField).injective p
        have hsurj_frob : Function.Surjective (frobenius v.localResidueField p) :=
          Finite.injective_iff_surjective.mp (frobenius_inj v.localResidueField p)
        obtain ⟨s, hs⟩ := hsurj_frob (IsLocalRing.residue v.localIntegers a_el)
        obtain ⟨b, hb⟩ := IsLocalRing.residue_surjective s
        have hlt_b : Valued.v (b.val * (ϖ ^ j).val) < 1 := by
          rw [map_mul, Units.val_pow_eq_pow_val, map_pow]
          exact (mul_le_of_le_one_left zero_le b.property).trans_lt
            (pow_lt_one₀ zero_le hϖ_lt hj.ne')
        have hw_val : Valued.v (1 + b.val * (ϖ ^ j).val) = 1 := by
          rw [add_comm, Valued.v.map_add_eq_of_lt_right (by simpa using hlt_b), map_one]
        have hw_ne : 1 + b.val * (ϖ ^ j).val ≠ 0 := fun h0 => zero_ne_one (by rw [← hw_val, h0, map_zero])
        let w : v.localFieldˣ := Units.mk0 (1 + b.val * (ϖ ^ j).val) hw_ne
        have hw_mem : w ∈ localUnits v := (mem_localUnits_iff_val h v w).mpr hw_val
        have hwp_val : (w ^ p).val = 1 + b.val ^ p * (ϖ ^ (p * j)).val := by
          rw [Units.val_pow_eq_pow_val]
          change (1 + b.val * (ϖ ^ j).val) ^ p = 1 + b.val ^ p * (ϖ ^ (p * j)).val
          rw [add_pow_char, one_pow, mul_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
            ← pow_mul, mul_comm j p]
        have hrem : u * (w ^ p)⁻¹ ∈ U (p * j + 1) := by
          refine ⟨(localUnits v).mul_mem hu.1 ((localUnits v).inv_mem ((localUnits v).pow_mem hw_mem p)),
            fun _ => ?_⟩
          have hdiff : (u * (w ^ p)⁻¹).val - 1 =
              ((a_el.val - b.val ^ p) * (ϖ ^ (p * j)).val) * ((w ^ p)⁻¹).val := by
            have h1 : (w ^ p).val * ((w ^ p)⁻¹).val = 1 := (w ^ p).mul_inv
            have h2 : a_el.val * (ϖ ^ (p * j)).val = u.val - 1 :=
              div_mul_cancel₀ _ (ϖ ^ (p * j)).ne_zero
            rw [Units.val_mul, sub_mul, h2]
            linear_combination h1 - hwp_val * ((w ^ p)⁻¹).val
          rw [hdiff, map_mul, map_mul,
            (mem_localUnits_iff_val h v _).mp ((localUnits v).inv_mem ((localUnits v).pow_mem hw_mem p)),
            mul_one, Units.val_pow_eq_pow_val, map_pow, pow_succ']
          have hle_ϖ : Valued.v (a_el.val - b.val ^ p) ≤ Valued.v ϖ.val := by
            rw [← val_lt_one_iff_le_unif h v]
            have hres0 : IsLocalRing.residue v.localIntegers (a_el - b ^ p) = 0 := by
              rw [map_sub, map_pow, hb]
              change IsLocalRing.residue v.localIntegers a_el - (frobenius v.localResidueField p) s = 0
              rw [hs, sub_self]
            exact Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp
              (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp
                ((IsLocalRing.residue_eq_zero_iff _).mp hres0)))
          exact mul_le_mul_of_nonneg_right hle_ϖ zero_le
        have hdecomp : u = (u * (w ^ p)⁻¹) * w ^ p := by group
        rw [hdecomp]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hrem)
          (Subgroup.mem_sup_right (Subgroup.mem_sup_left ⟨w, rfl⟩))
      have htop : (H (p * j + 1)).subgroupOf (H (p * j)) = ⊤ := by
        rw [heqH, Subgroup.subgroupOf_self]
      rw [htop]
      exact Nat.card_eq_one_iff_unique.mpr ⟨QuotientGroup.subsingleton_quotient_top, ⟨1⟩⟩
    · have hinter : (U n ⊓ H (n + 1)) = U (n + 1) := by
        apply le_antisymm _ (le_inf (congSubgroup_anti h v (Nat.le_succ n)) le_sup_left)
        rintro u ⟨hun, hH1⟩
        have hH1_eq : H (n + 1) = U (n + 1) ⊔ P := by
          change U (n + 1) ⊔ (P ⊔ U (p * kv + 1)) = U (n + 1) ⊔ P
          rw [sup_comm P (U (p * kv + 1)), ← sup_assoc, sup_eq_left.mpr hU_le]
        have hH1' : u ∈ U (n + 1) ⊔ P := hH1_eq ▸ hH1
        obtain ⟨a, ha, _, ⟨w, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp hH1'
        have hwp_Un : w ^ p ∈ U n := by
          have : w ^ p = a⁻¹ * (a * w ^ p) := by group
          rw [this]
          exact (U n).mul_mem (congSubgroup_anti h v (Nat.le_succ n) ((U (n + 1)).inv_mem ha)) hun
        have hwp_U1 : w ^ p ∈ U (n + 1) := by
          refine ⟨hwp_Un.1, fun _ => ?_⟩
          have hwp_sub : (w ^ p).val - 1 = (w.val - 1) ^ p := by
            rw [Units.val_pow_eq_pow_val, sub_pow_char, one_pow]
          rw [hwp_sub]
          by_cases h0 : w.val - 1 = 0
          · simp [h0, zero_pow hp.out.ne_zero]
          · let z : v.localFieldˣ := Units.mk0 (w.val - 1) h0
            have hle_n : Valued.v (z.val ^ p) ≤ Valued.v ϖ.val ^ n := by
              have h1 := hwp_Un.2 hn1
              rw [hwp_sub] at h1
              exact h1
            rw [map_pow, val_eq_zpow_ordAt h v z, ← zpow_natCast, ← zpow_mul, ← zpow_natCast] at hle_n
            change Valued.v (z.val ^ p) ≤ Valued.v ϖ.val ^ (n + 1)
            rw [map_pow, val_eq_zpow_ordAt h v z, ← zpow_natCast, ← zpow_mul, ← zpow_natCast]
            have hge_n : (n : ℤ) ≤ ordAt h v z * (p : ℤ) :=
              (zpow_right_strictAnti₀ (zero_lt_iff.mpr hϖ_ne) hϖ_lt).le_iff_ge.mp hle_n
            have hne_n : ordAt h v z * (p : ℤ) ≠ (n : ℤ) := by
              intro heq
              apply hdvd
              have hnn : 0 ≤ ordAt h v z := by nlinarith [hp.out.pos]
              refine ⟨(ordAt h v z).toNat, ?_⟩
              have h1 : (p : ℤ) * ((ordAt h v z).toNat : ℤ) = (n : ℤ) := by
                rw [Int.toNat_of_nonneg hnn, mul_comm]; exact heq
              exact_mod_cast h1.symm
            exact (zpow_right_strictAnti₀ (zero_lt_iff.mpr hϖ_ne) hϖ_lt).antitone (by push_cast; omega)
        exact (U (n + 1)).mul_mem ha hwp_U1
      have hH_eq_sup : H n = U n ⊔ H (n + 1) := by
        change U n ⊔ K = U n ⊔ (U (n + 1) ⊔ K)
        conv_rhs => rw [← sup_assoc, sup_eq_left.mpr (congSubgroup_anti h v (Nat.le_succ n))]
      have hstep_eq : Nat.card (H n ⧸ (H (n + 1)).subgroupOf (H n)) =
          Nat.card (U n ⧸ (U (n + 1)).subgroupOf (U n)) := by
        rw [hH_eq_sup, quotient_sup_card (U n) (H (n + 1)), hinter]
      rw [hstep_eq]
      exact congSubgroup_step_card h v hn1
  have htele (m : ℕ) (hm : m ≤ p * kv) :
      Nat.card (H 1 ⧸ (H (m + 1)).subgroupOf (H 1)) =
        ∏ n ∈ Finset.Icc 1 m, if p ∣ n then 1 else Nat.card k ^ v.degree := by
    induction m with
    | zero =>
      simp only [zero_add, Subgroup.subgroupOf_self, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0),
        Finset.prod_empty]
      exact Nat.card_eq_one_iff_unique.mpr ⟨QuotientGroup.subsingleton_quotient_top, ⟨1⟩⟩
    | succ m ih =>
      have hle : H (m + 2) ≤ H (m + 1) := hH_anti (Nat.le_succ _)
      have hle1 : H (m + 1) ≤ H 1 := hH_anti (by omega)
      let N₁ := (H (m + 1)).subgroupOf (H 1)
      let N₂ := (H (m + 2)).subgroupOf (H 1)
      have hN21 : N₂ ≤ N₁ := Subgroup.subgroupOf_mono (H 1) hle
      have hmul := quotient_tower_card hN21
      let e1 : N₁ ≃* H (m + 1) :=
        { toFun := fun x => ⟨x.val.val, x.property⟩
          invFun := fun y => ⟨⟨y.val, hle1 y.property⟩, y.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      let φ1 : N₁ →* H (m + 1) ⧸ (H (m + 2)).subgroupOf (H (m + 1)) :=
        (QuotientGroup.mk' _).comp e1.toMonoidHom
      have hsurj1 : Function.Surjective φ1 := (QuotientGroup.mk'_surjective _).comp e1.surjective
      have hker1 : φ1.ker = N₂.subgroupOf N₁ := by
        ext ⟨⟨x, hx1⟩, hx⟩
        change QuotientGroup.mk' ((H (m + 2)).subgroupOf (H (m + 1))) ⟨x, hx⟩ = 1 ↔ x ∈ H (m + 2)
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        rfl
      let eqvS := (QuotientGroup.quotientMulEquivOfEq hker1.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ1 hsurj1)
      rw [hmul, ih (by omega), Nat.card_congr eqvS.toEquiv,
        hH_step (m + 1) (Nat.succ_pos m) hm]
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), mul_comm]
  have hcount : ((Finset.Icc 1 (p * kv)).filter (fun n => ¬ p ∣ n)).card = (p - 1) * kv := by
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (p * kv)) (p := fun n => p ∣ n)
    have hcard_all : (Finset.Icc 1 (p * kv)).card = p * kv := by simp
    have hcard_div : ((Finset.Icc 1 (p * kv)).filter (fun n => p ∣ n)).card = kv := by
      have heq : (Finset.Icc 1 (p * kv)).filter (fun n => p ∣ n) =
          (Finset.Icc 1 kv).image (fun j => p * j) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨h1, h2⟩, ⟨j, rfl⟩⟩
          refine ⟨j, ⟨?_, Nat.le_of_mul_le_mul_left h2 hp.out.pos⟩, rfl⟩
          by_contra h0; push Not at h0; interval_cases j; simp at h1
        · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
          exact ⟨⟨by nlinarith [hp.out.pos], Nat.mul_le_mul_left p h2⟩, ⟨j, rfl⟩⟩
      rw [heq, Finset.card_image_of_injective _ (fun a b hab => Nat.mul_left_cancel hp.out.pos hab)]
      simp
    rw [hcard_all, hcard_div] at hpart
    have : (p - 1) * kv + kv = p * kv := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left kv hp.out.pos)]
    omega
  have hprod_val : ∏ n ∈ Finset.Icc 1 (p * kv), (if p ∣ n then 1 else Nat.card k ^ v.degree) =
      (Nat.card k ^ v.degree) ^ ((p - 1) * kv) := by
    rw [← Finset.prod_filter_not_mul_prod_filter (Finset.Icc 1 (p * kv)) (fun n => p ∣ n)]
    have h1 : ∏ n ∈ (Finset.Icc 1 (p * kv)).filter (fun n => p ∣ n),
        (if p ∣ n then 1 else Nat.card k ^ v.degree) = 1 :=
      Finset.prod_eq_one fun n hn => by simp [(Finset.mem_filter.mp hn).2]
    have h2 : ∏ n ∈ (Finset.Icc 1 (p * kv)).filter (fun n => ¬ p ∣ n),
        (if p ∣ n then 1 else Nat.card k ^ v.degree) =
        (Nat.card k ^ v.degree) ^ ((p - 1) * kv) := by
      rw [Finset.prod_congr rfl fun n hn => ite_eq_right_iff.mpr fun h' => ((Finset.mem_filter.mp hn).2 h').elim,
        Finset.prod_const, hcount]
    rw [h1, h2, mul_one]
  have hH_end : K.subgroupOf (H 1) = (H (p * kv + 1)).subgroupOf (H 1) := by
    congr 1
    exact (sup_eq_right.mpr le_sup_right).symm
  rw [quotient_tower_card (le_sup_right : K ≤ H 1)]
  have hH1_card : Nat.card (v.localFieldˣ ⧸ H 1) = p := by
    change Nat.card (v.localFieldˣ ⧸ (U 1 ⊔ K)) = p
    rw [← hO_eq]
    exact hstep1
  rw [hH1_card, hH_end, htele (p * kv) le_rfl, hprod_val]

/-- Hensel/Cauchy lifting on `U_1`: for prime `ℓ ≠ p`, every 1-unit is an `ℓ`-th power. -/
theorem local_kummer_one_units_le_pows (h : IsGlobalFunctionField k F)
    {p ℓ : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hℓ : Nat.Prime ℓ) (hneq : p ≠ ℓ)
    (v : GlobalFunctionFieldPlace k F) :
    congSubgroup h v 1 ≤ (powMonoidHom ℓ : v.localFieldˣ →* v.localFieldˣ).range := by
  classical
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have : CharP v.localField p :=
    charP_of_injective_algebraMap (algebraMap F v.localField).injective p
  let ϖ := uniformizerAt h v
  have hϖ_lt := val_uniformizerAt_lt_one h v
  have hℓ_unit : Valued.v (ℓ : v.localField) = 1 := by
    have hℓ0 : (ℓ : k) ≠ 0 := by
      intro h0
      exact hneq ((Nat.prime_dvd_prime_iff_eq hp.out hℓ).mp ((CharP.cast_eq_zero_iff k p ℓ).mp h0))
    have h1 : (ℓ : v.localField) = algebraMap F v.localField (algebraMap k F (ℓ : k)) := by simp
    rw [h1, v.valuation_algebraMap]
    exact v.isTrivialOn.eq_one (ℓ : k) hℓ0
  intro u hu
  have hstep (n : ℕ) (hn : 1 ≤ n) (w : v.localFieldˣ) (hw : w ∈ congSubgroup h v n) :
      ∃ y : v.localFieldˣ, y ∈ congSubgroup h v n ∧ w * (y ^ ℓ)⁻¹ ∈ congSubgroup h v (n + 1) := by
    let z : v.localField := (w.val - 1) / (ℓ : v.localField)
    have hz_le : Valued.v z ≤ Valued.v ϖ.val ^ n := by
      rw [show z = (w.val - 1) / (ℓ : v.localField) from rfl, map_div₀, hℓ_unit, div_one]
      exact hw.2 hn
    have hz_lt : Valued.v z < 1 := hz_le.trans_lt (pow_lt_one₀ zero_le hϖ_lt (by omega))
    have hy_val : Valued.v (1 + z) = 1 := by
      rw [add_comm, Valued.v.map_add_eq_of_lt_right (by simpa using hz_lt), map_one]
    have hy_ne : 1 + z ≠ 0 := fun h0 => zero_ne_one (by rw [← hy_val, h0, map_zero])
    let y : v.localFieldˣ := Units.mk0 (1 + z) hy_ne
    have hy_mem : y ∈ congSubgroup h v n :=
      ⟨(mem_localUnits_iff_val h v y).mpr hy_val, fun _ => by simpa [y] using hz_le⟩
    refine ⟨y, hy_mem, (localUnits v).mul_mem hw.1 ((localUnits v).inv_mem ((localUnits v).pow_mem hy_mem.1 ℓ)),
      fun _ => ?_⟩
    have hbin : (1 + z) ^ ℓ - w.val =
        ∑ j ∈ (Finset.range (ℓ + 1)).filter (fun j => 2 ≤ j),
          ((Nat.choose ℓ j : ℕ) : v.localField) * z ^ j := by
      have h01 : Finset.range (ℓ + 1) =
          insert 0 (insert 1 ((Finset.range (ℓ + 1)).filter (fun j => 2 ≤ j))) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter]
        have := hℓ.two_le; omega
      have hpow_exp : (1 + z) ^ ℓ = 1 + (ℓ : v.localField) * z +
          ∑ j ∈ (Finset.range (ℓ + 1)).filter (fun j => 2 ≤ j),
            ((Nat.choose ℓ j : ℕ) : v.localField) * z ^ j := by
        rw [add_comm 1 z, add_pow]
        conv_lhs => rw [h01, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one,
          pow_one, Nat.choose_one_right]
        have hsum_eq : ∑ x ∈ (Finset.range (ℓ + 1)).filter (fun j => 2 ≤ j),
            z ^ x * (Nat.choose ℓ x : v.localField) =
            ∑ x ∈ (Finset.range (ℓ + 1)).filter (fun j => 2 ≤ j),
            (Nat.choose ℓ x : v.localField) * z ^ x :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [hsum_eq, mul_comm z (ℓ : v.localField), add_assoc]
      have hℓ_ne : (ℓ : v.localField) ≠ 0 := fun h0 => zero_ne_one (by rw [← hℓ_unit, h0, map_zero])
      have h1z : 1 + (ℓ : v.localField) * z = w.val := by
        rw [mul_div_cancel₀ _ hℓ_ne, add_sub_cancel]
      rw [hpow_exp, h1z, add_sub_cancel_left]
    have hdiff : (w * (y ^ ℓ)⁻¹).val - 1 = -((1 + z) ^ ℓ - w.val) * ((y ^ ℓ)⁻¹).val := by
      have h1 : (1 + z) ^ ℓ * ((y ^ ℓ)⁻¹).val = 1 := by
        change y.val ^ ℓ * ((y ^ ℓ)⁻¹).val = 1
        rw [← Units.val_pow_eq_pow_val y ℓ]
        exact (y ^ ℓ).mul_inv
      rw [Units.val_mul]
      calc w.val * ((y ^ ℓ)⁻¹).val - 1
          = w.val * ((y ^ ℓ)⁻¹).val - (1 + z) ^ ℓ * ((y ^ ℓ)⁻¹).val := by rw [h1]
        _ = -((1 + z) ^ ℓ - w.val) * ((y ^ ℓ)⁻¹).val := by rw [← sub_mul, neg_sub]
    rw [hdiff, map_mul, Valuation.map_neg,
      (mem_localUnits_iff_val h v _).mp ((localUnits v).inv_mem ((localUnits v).pow_mem hy_mem.1 ℓ)),
      mul_one, hbin]
    have hsum_le : ∀ (T : Finset ℕ),
        (∀ j ∈ T, Valued.v (((Nat.choose ℓ j : ℕ) : v.localField) * z ^ j) ≤ Valued.v ϖ.val ^ (n + 1)) →
        Valued.v (∑ j ∈ T, ((Nat.choose ℓ j : ℕ) : v.localField) * z ^ j) ≤ Valued.v ϖ.val ^ (n + 1) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | insert a T ha ih =>
        intro hT; rw [Finset.sum_insert ha]
        exact (Valued.v.map_add _ _).trans (max_le
          (hT a (Finset.mem_insert_self _ _)) (ih fun j hj => hT j (Finset.mem_insert_of_mem hj)))
    apply hsum_le
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
    rw [map_mul, map_pow]
    have hnat_le : ∀ m : ℕ, Valued.v (m : v.localField) ≤ 1 := by
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        rw [Nat.cast_succ]
        exact (Valued.v.map_add _ _).trans (max_le ihm (by simp))
    refine (mul_le_of_le_one_left zero_le (hnat_le _)).trans ?_
    have hpow1 : Valued.v z ^ j ≤ (Valued.v ϖ.val ^ n) ^ j := pow_le_pow_left' hz_le j
    rw [← pow_mul] at hpow1
    exact hpow1.trans (pow_le_pow_of_le_one zero_le hϖ_lt.le (by nlinarith))
  let stepFn : ∀ (n : ℕ), {p : v.localFieldˣ × v.localFieldˣ //
      p.1 ∈ localUnits v ∧ p.2 ∈ congSubgroup h v (n + 1) ∧ p.1 ^ ℓ * p.2 = u} :=
    Nat.rec ⟨(1, u), (localUnits v).one_mem, hu, by simp⟩ fun n prev =>
      let hs := hstep (n + 1) (Nat.succ_pos n) prev.val.2 prev.property.2.1
      let y := hs.choose
      let hy := hs.choose_spec
      ⟨(prev.val.1 * y, prev.val.2 * (y ^ ℓ)⁻¹),
        (localUnits v).mul_mem prev.property.1 hy.1.1,
        hy.2,
        by rw [mul_pow, mul_assoc, mul_left_comm (y ^ ℓ), mul_inv_cancel, mul_one, prev.property.2.2]⟩
  let seq : ℕ → v.localField := fun n => (stepFn n).val.1.val
  have hcauchy : CauchySeq seq := by
    rw [(Valued.hasBasis_uniformity v.localField v.valSubring.ValueGroup).cauchySeq_iff]
    intro γ _
    obtain ⟨N, _, hN_lt⟩ := exists_unif_pow_lt_restrict h v γ
    have hstep_diff (m : ℕ) : Valued.v (seq (m + 1) - seq m) ≤ Valued.v ϖ.val ^ (m + 1) := by
      let hs := hstep (m + 1) (Nat.succ_pos m) (stepFn m).val.2 (stepFn m).property.2.1
      let y := hs.choose
      have hy := hs.choose_spec
      have heq : seq (m + 1) - seq m = (stepFn m).val.1.val * (y.val - 1) := by
        change (stepFn m).val.1.val * y.val - (stepFn m).val.1.val = _
        rw [mul_sub, mul_one]
      rw [heq, map_mul, (mem_localUnits_iff_val h v _).mp (stepFn m).property.1, one_mul]
      exact hy.1.2 (Nat.succ_pos m)
    have hle_diff : ∀ m n, N ≤ m → m ≤ n → Valued.v (seq n - seq m) ≤ Valued.v ϖ.val ^ N := by
      intro m n hm hmn
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      induction d with
      | zero => simp
      | succ d ih =>
        have hdecomp : seq (m + (d + 1)) - seq m =
            (seq (m + d + 1) - seq (m + d)) + (seq (m + d) - seq m) := by
          exact (sub_add_sub_cancel (seq (m + (d + 1))) (seq (m + d)) (seq m)).symm
        rw [hdecomp]
        refine (Valued.v.map_add _ _).trans (max_le ?_ (ih (Nat.le_add_right m d)))
        exact (hstep_diff (m + d)).trans (pow_le_pow_of_le_one zero_le hϖ_lt.le (by omega))
    refine ⟨N, fun m hm n hn => ?_⟩
    change Valued.v.restrict (seq n - seq m) < γ.val
    apply hN_lt
    rcases le_total m n with hmn | hnm
    · exact hle_diff m n hm hmn
    · rw [← Valuation.map_neg, neg_sub]
      exact hle_diff n m hn hnm
  obtain ⟨lim, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hr_tend : Tendsto (fun n => (stepFn n).val.2.val) atTop (𝓝 1) := by
    rw [← tendsto_sub_nhds_zero_iff,
      (Valued.hasBasis_nhds_zero v.localField v.valSubring.ValueGroup).tendsto_right_iff]
    intro γ _
    obtain ⟨N, _, hN_lt⟩ := exists_unif_pow_lt_restrict h v γ
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    exact hN_lt _ (((stepFn n).property.2.1.2 (Nat.succ_pos n)).trans
      (pow_le_pow_of_le_one zero_le hϖ_lt.le (by omega)))
  have hprod_tend : Tendsto (fun n => seq n ^ ℓ * (stepFn n).val.2.val) atTop (𝓝 (lim ^ ℓ * 1)) :=
    (hlim.pow ℓ).mul hr_tend
  have hconst : ∀ n, seq n ^ ℓ * (stepFn n).val.2.val = u.val := fun n => by
    have := congrArg Units.val (stepFn n).property.2.2
    simpa [seq] using this
  simp_rw [hconst, mul_one] at hprod_tend
  have hlim_pow : lim ^ ℓ = u.val := (tendsto_nhds_unique tendsto_const_nhds hprod_tend).symm
  have hlim_ne : lim ≠ 0 := fun h0 => u.ne_zero (by rw [← hlim_pow, h0, zero_pow hℓ.ne_zero])
  exact ⟨Units.mk0 lim hlim_ne, Units.ext (by
    change (Units.mk0 lim hlim_ne ^ ℓ).val = u.val
    rw [Units.val_pow_eq_pow_val]; exact hlim_pow)⟩

/-- Residue map on local units `localUnits v →* v.localResidueFieldˣ`. -/
def localResUnit (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F) :
    localUnits v →* v.localResidueFieldˣ where
  toFun u :=
    Units.mk0
      (IsLocalRing.residue v.localIntegers ⟨u.val.val, ((mem_localUnits_iff_val h v u.val).mp u.property).le⟩)
      (by
        intro hr0
        have hlt := Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp
          (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp
            ((IsLocalRing.residue_eq_zero_iff _).mp hr0)))
        exact hlt.ne ((mem_localUnits_iff_val h v u.val).mp u.property))
  map_one' := by
    apply Units.ext
    change IsLocalRing.residue v.localIntegers (1 : v.localIntegers) = 1
    exact map_one (IsLocalRing.residue v.localIntegers)
  map_mul' a b := by
    apply Units.ext
    let xa : v.localIntegers := ⟨a.val.val, ((mem_localUnits_iff_val h v a.val).mp a.property).le⟩
    let xb : v.localIntegers := ⟨b.val.val, ((mem_localUnits_iff_val h v b.val).mp b.property).le⟩
    change IsLocalRing.residue v.localIntegers (xa * xb) =
      IsLocalRing.residue v.localIntegers xa * IsLocalRing.residue v.localIntegers xb
    exact map_mul (IsLocalRing.residue v.localIntegers) xa xb

theorem localResUnit_surjective (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F) :
    Function.Surjective (localResUnit h v) := by
  intro y
  obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective y.val
  have ha_val : Valued.v a.val = 1 := by
    by_contra hne
    have hlt : Valued.v a.val < 1 := lt_of_le_of_ne a.property hne
    exact y.ne_zero (ha ▸ (IsLocalRing.residue_eq_zero_iff _).mpr
      ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr
        (Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr hlt))))
  have ha_ne : a.val ≠ 0 := fun h0 => zero_ne_one (by rw [← ha_val, h0, map_zero])
  let u : v.localFieldˣ := Units.mk0 a.val ha_ne
  exact ⟨⟨u, (mem_localUnits_iff_val h v u).mpr ha_val⟩, Units.ext ha⟩

/-- Exact local Kummer cardinality: for prime `ℓ ≠ p` dividing `|kˣ|`,
every 1-unit is an `ℓ`-th power (`U_1 ≤ (L_vˣ)^ℓ`) and `|L_vˣ / (L_vˣ)^ℓ| = ℓ ^ 2`. -/
theorem local_kummer_quotient_card (h : IsGlobalFunctionField k F)
    {p ℓ : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hℓ : Nat.Prime ℓ) (hneq : p ≠ ℓ) (hdvd : ℓ ∣ Nat.card kˣ)
    (v : GlobalFunctionFieldPlace k F) :
    congSubgroup h v 1 ≤ (powMonoidHom ℓ : v.localFieldˣ →* v.localFieldˣ).range ∧
    Nat.card (v.localFieldˣ ⧸ (powMonoidHom ℓ : v.localFieldˣ →* v.localFieldˣ).range) = ℓ ^ 2 := by
  classical
  have hU1_le := local_kummer_one_units_le_pows h hℓ hneq v
  refine ⟨hU1_le, ?_⟩
  let ϖ := uniformizerAt h v
  let P : Subgroup v.localFieldˣ := (powMonoidHom ℓ : v.localFieldˣ →* v.localFieldˣ).range
  let ordMod : v.localFieldˣ →* Multiplicative (ZMod ℓ) :=
    { toFun := fun x => Multiplicative.ofAdd ((ordAt h v x : ℤ) : ZMod ℓ)
      map_one' := by simp [ordAt_one]
      map_mul' := fun x y => by simp [ordAt_mul] }
  have hord_surj : Function.Surjective ordMod := by
    intro y
    refine ⟨ϖ ^ (Multiplicative.toAdd y).val, ?_⟩
    apply Multiplicative.toAdd.injective
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    simp [ordMod, ← zpow_natCast, ordAt_zpow, ϖ, ordAt_uniformizerAt]
  have hord_ker : ordMod.ker = localUnits v ⊔ P := by
    ext x
    simp only [MonoidHom.mem_ker, ordMod, MonoidHom.coe_mk, OneHom.coe_mk]
    constructor
    · intro hx
      have hdvd_o : (ℓ : ℤ) ∣ ordAt h v x := by
        have h1 := congrArg Multiplicative.toAdd hx
        simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using h1
      obtain ⟨q, hq⟩ := hdvd_o
      have hu : x * (ϖ ^ q)⁻¹ ^ ℓ ∈ localUnits v := by
        rw [← ordAt_eq_zero_iff h v, ordAt_mul, ← zpow_natCast,
          ordAt_zpow, ordAt_inv_eq h v, ordAt_zpow]
        have hϖ1 : ordAt h v ϖ = 1 := ordAt_uniformizerAt h v
        rw [hϖ1, hq]
        simp only [mul_one, mul_neg, add_neg_cancel]
      have hdecomp : x = (x * (ϖ ^ q)⁻¹ ^ ℓ) * (ϖ ^ q) ^ ℓ := by
        rw [mul_assoc, inv_pow, inv_mul_cancel, mul_one]
      rw [hdecomp]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hu) (Subgroup.mem_sup_right ⟨ϖ ^ q, rfl⟩)
    · intro hx
      obtain ⟨a, ha, _, ⟨w, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp hx
      apply Multiplicative.toAdd.injective
      rw [toAdd_ofAdd, toAdd_one, ordAt_mul, (ordAt_eq_zero_iff h v a).mpr ha,
        powMonoidHom_apply, ← zpow_natCast, ordAt_zpow]
      simp
  have hstep1 : Nat.card (v.localFieldˣ ⧸ (localUnits v ⊔ P)) = ℓ := by
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    rw [← hord_ker, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ordMod hord_surj).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let Pκ : Subgroup v.localResidueFieldˣ :=
    (powMonoidHom ℓ : v.localResidueFieldˣ →* v.localResidueFieldˣ).range
  let ψ : localUnits v →* (v.localResidueFieldˣ ⧸ Pκ) :=
    (QuotientGroup.mk' Pκ).comp (localResUnit h v)
  have hψ_surj : Function.Surjective ψ :=
    (QuotientGroup.mk'_surjective Pκ).comp (localResUnit_surjective h v)
  have hψ_ker : ψ.ker = P.subgroupOf (localUnits v) := by
    ext ⟨u, hu⟩
    change QuotientGroup.mk' Pκ (localResUnit h v ⟨u, hu⟩) = 1 ↔ u ∈ P
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨y, hy⟩
      rw [powMonoidHom_apply] at hy
      obtain ⟨⟨b, hb⟩, hby⟩ := localResUnit_surjective h v y
      have hU1 : u * (b ^ ℓ)⁻¹ ∈ congSubgroup h v 1 := by
        refine ⟨(localUnits v).mul_mem hu ((localUnits v).inv_mem ((localUnits v).pow_mem hb ℓ)), fun _ => ?_⟩
        have hdiff : (u * (b ^ ℓ)⁻¹).val - 1 = (u.val - b.val ^ ℓ) * ((b ^ ℓ)⁻¹).val := by
          have h1 : b.val ^ ℓ * ((b ^ ℓ)⁻¹).val = 1 := by
            rw [← Units.val_pow_eq_pow_val b ℓ]
            exact (b ^ ℓ).mul_inv
          rw [Units.val_mul]
          calc u.val * ((b ^ ℓ)⁻¹).val - 1
              = u.val * ((b ^ ℓ)⁻¹).val - b.val ^ ℓ * ((b ^ ℓ)⁻¹).val := by rw [h1]
            _ = (u.val - b.val ^ ℓ) * ((b ^ ℓ)⁻¹).val := (sub_mul _ _ _).symm
        rw [hdiff, map_mul,
          (mem_localUnits_iff_val h v _).mp ((localUnits v).inv_mem ((localUnits v).pow_mem hb ℓ)),
          mul_one, pow_one, ← val_lt_one_iff_le_unif h v]
        have hres0 : IsLocalRing.residue v.localIntegers
            (⟨u.val, ((mem_localUnits_iff_val h v u).mp hu).le⟩ -
             ⟨b.val, ((mem_localUnits_iff_val h v b).mp hb).le⟩ ^ ℓ) = 0 := by
          rw [RingHom.map_sub, RingHom.map_pow]
          have h1 : (localResUnit h v ⟨u, hu⟩).val = (localResUnit h v ⟨b, hb⟩).val ^ ℓ := by
            rw [← Units.val_pow_eq_pow_val, hby, hy]
          exact sub_eq_zero.mpr h1
        exact Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp
          (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp
            ((IsLocalRing.residue_eq_zero_iff _).mp hres0)))
      obtain ⟨w, hw⟩ := hU1_le hU1
      rw [powMonoidHom_apply] at hw
      refine ⟨w * b, ?_⟩
      change (w * b) ^ ℓ = u
      rw [mul_pow, hw, inv_mul_cancel_right]
    · rintro ⟨w, hw⟩
      rw [powMonoidHom_apply] at hw
      have hw_mem : w ∈ localUnits v := by
        rw [← ordAt_eq_zero_iff h v]
        have h0 := (ordAt_eq_zero_iff h v u).mpr hu
        rw [← hw, ← zpow_natCast, ordAt_zpow] at h0
        exact (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast hℓ.ne_zero)
      refine ⟨localResUnit h v ⟨w, hw_mem⟩, ?_⟩
      change (localResUnit h v ⟨w, hw_mem⟩) ^ ℓ = localResUnit h v ⟨u, hu⟩
      rw [← map_pow]
      congr 1
      exact Subtype.ext hw
  have hκ_dvd : ℓ ∣ Nat.card v.localResidueFieldˣ := by
    have : Finite k := h.1
    have : Finite v.localResidueField := v.localResidueField_finite h
    let emb : kˣ →* v.localResidueFieldˣ := Units.map (algebraMap k v.localResidueField).toMonoidHom
    have hemb_inj : Function.Injective emb := fun a b hab =>
      Units.ext ((algebraMap k v.localResidueField).injective (congrArg Units.val hab))
    have hcard_eq : Nat.card kˣ = Nat.card emb.range :=
      Nat.card_congr (Equiv.ofBijective emb.rangeRestrict
        ⟨fun a b h => hemb_inj (congrArg Subtype.val h), fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩)
    exact hdvd.trans (hcard_eq ▸ Subgroup.card_subgroup_dvd_card emb.range)
  have hstep2_κ : Nat.card (v.localResidueFieldˣ ⧸ Pκ) = ℓ := by
    have : Finite v.localResidueField := v.localResidueField_finite h
    exact cyclic_pow_quotient_card hℓ.pos hκ_dvd
  have hstep2 : Nat.card (localUnits v ⧸ P.subgroupOf (localUnits v)) = ℓ := by
    rw [← hψ_ker, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv,
      hstep2_κ]
  have htop_mul : Nat.card (v.localFieldˣ ⧸ P) =
      Nat.card (v.localFieldˣ ⧸ (localUnits v ⊔ P)) *
        Nat.card (localUnits v ⧸ P.subgroupOf (localUnits v)) := by
    have hsub_eq : (localUnits v ⊓ P).subgroupOf (localUnits v) = P.subgroupOf (localUnits v) := by
      ext ⟨a, ha⟩
      simp [Subgroup.mem_subgroupOf]
    rw [quotient_tower_card (le_sup_right : P ≤ localUnits v ⊔ P),
      quotient_sup_card (localUnits v) P, hsub_eq]
  rw [htop_mul, hstep1, hstep2, sq]

end LocalCardinalities

end
end GL1LocalFiltration
