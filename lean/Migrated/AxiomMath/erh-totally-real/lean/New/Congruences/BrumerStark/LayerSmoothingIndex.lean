import New.Congruences.BrumerStark.CMRayRegulator
import New.Congruences.BrumerStark.DyadicLayerIndex
import New.Congruences.BrumerStark.RayClassSmoothingIndex
import New.Congruences.FirstOrder.RitterWeissFiniteJoin
import New.Congruences.FirstOrder.RitterWeissSplitDyadicPlaces

/-!
# Equivariant Layer Identifications & Exact Odd/Dyadic Smoothing-Index Comparisons

This file supplies the equivariant identifications and smoothing-index comparisons needed by BOTH
the dyadic (`ERH.DKSWAtTwoInput k`) and odd (`ERH.DasguptaKakdeOddInput k`) Brumer–Stark
assemblies:

* **Part 1 — Exact CM unit index & all-primes (`ℓ = 2` & odd) `S = ∅ → U` ray-class ratio:**
  - `New.BrumerStark.two_mul_index_realUnitsSubgroup`: `2 * [(𝓞 H)ˣ : (𝓞 H⁺)ˣ] = Q_H * w_H`;
  - `New.BrumerStark.card_ideleRayClassGroup_empty_cm_ratio`: exact `ℕ` ratio of `#Cl^T(H)` to
    `#Cl^{T⁺}(H⁺)` with NO odd-prime restriction;
  - `New.BrumerStark.ordOnS` & `New.BrumerStark.card_ideleRayClassGroup_empty_eq_mul_index`:
    exact quotient-by-`S`-primes formula `#Cl^T(K) = #Cl_S^T(K) * [ℤ^S : ord_S(𝓞_{K,S,T}ˣ)]`;
  - `New.BrumerStark.card_ideleRayClassGroup_fixed_cm_ratio` &
    `New.BrumerStark.card_cm_fixed_cone_mul_eq`: exact `ℕ` formula for the `cmFixedPlaces`
    cone order `#(M / (1+c)M)` (DKSW Lemma 2.12–2.13, eliminating regulator determinants!).
-/

noncomputable section

open IsDedekindDomain NumberField Set Subgroup Units FiniteAdeleRing QuotientGroup
open scoped Classical Pointwise NumberField.AdeleRing New.OddPart.RitterWeiss.Tate.DiscreteCoefficients

namespace New.BrumerStark

/-! ## Part 1: Exact CM unit index & all-primes (`ℓ = 2` & odd) `S = ∅ → U` ray-class ratio -/

section AllPrimesCMRayRatio

/-- **Exact CM unit index:** for every CM number field `H`,
`2 * [(𝓞 H)ˣ : (𝓞 H⁺)ˣ] = Q_H * w_H`. -/
theorem two_mul_index_realUnitsSubgroup (H : Type) [Field H] [NumberField H] [IsCMField H] :
    2 * (realUnitsSubgroup H).index = hasseUnitIndex H * NumberField.Units.torsionOrder H := by
  let T : Subgroup (𝓞 H)ˣ := NumberField.Units.torsion H
  let R : Subgroup (𝓞 H)ˣ := realUnitsSubgroup H
  have hR_le : R ≤ hasseUnitSubgroup H := le_sup_right
  have hmul_idx : R.relIndex (hasseUnitSubgroup H) * (hasseUnitSubgroup H).index = R.index :=
    Subgroup.relIndex_mul_index hR_le
  have hrel : R.relIndex (hasseUnitSubgroup H) = (T ⊓ R).relIndex T := by
    change R.relIndex (T ⊔ R) = (T ⊓ R).relIndex T
    rw [Subgroup.relIndex_sup_right]
    unfold Subgroup.relIndex
    congr 1
    ext x
    simp
  let F := maximalRealSubfield H
  let ι : (𝓞 F)ˣ →* (𝓞 H)ˣ := Units.map (algebraMap (𝓞 F) (𝓞 H)).toMonoidHom
  have hι_inj : Function.Injective ι := fun u v huv ↦ by
    apply Units.ext
    exact FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 H) (congrArg Units.val huv)
  have h_equiv_tors : NumberField.Units.torsion F ≃* (T ⊓ R : Subgroup (𝓞 H)ˣ) := by
    refine MulEquiv.ofBijective
      ({ toFun := fun u ↦ ⟨ι u.1, by
           refine ⟨?_, ⟨u.1, rfl⟩⟩
           change IsOfFinOrder (ι u.1)
           obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 u.2
           exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [← map_pow, hp, map_one]⟩⟩
         map_one' := Subtype.ext (map_one ι)
         map_mul' := fun a b ↦ Subtype.ext (map_mul ι a.1 b.1) } :
        NumberField.Units.torsion F →* (T ⊓ R : Subgroup (𝓞 H)ˣ))
      ⟨fun a b hab ↦ Subtype.ext (hι_inj (congrArg Subtype.val hab)), ?_⟩
    rintro ⟨x, hxT, ⟨v, rfl⟩⟩
    have hv_fin : IsOfFinOrder v := by
      have hx_fin : IsOfFinOrder (ι v) := hxT
      obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hx_fin
      refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hι_inj ?_⟩
      rw [map_pow, map_one, hpow]
    exact ⟨⟨v, hv_fin⟩, rfl⟩
  have hcard_inf : Nat.card (T ⊓ R : Subgroup (𝓞 H)ˣ) = 2 := by
    rw [← Nat.card_congr h_equiv_tors.toEquiv]
    exact torsionOrder_eq_two_of_isTotallyReal F
  have hT_card : Nat.card T = (T ⊓ R).relIndex T * Nat.card (T ⊓ R : Subgroup (𝓞 H)ˣ) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup ((T ⊓ R).subgroupOf T)
    have h2 : Nat.card ((T ⊓ R).subgroupOf T) = Nat.card (T ⊓ R : Subgroup (𝓞 H)ˣ) := by
      refine Nat.card_congr
        { toFun := fun ⟨⟨x, hxT⟩, hx⟩ ↦ ⟨x, hxT, hx.2⟩
          invFun := fun ⟨x, hxT, hxR⟩ ↦ ⟨⟨x, hxT⟩, hxT, hxR⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    rw [h2] at h1
    exact h1
  have h2_rel : 2 * R.relIndex (hasseUnitSubgroup H) = NumberField.Units.torsionOrder H := by
    rw [hrel]
    change 2 * (T ⊓ R).relIndex T = Nat.card T
    rw [hT_card, hcard_inf, mul_comm]
  calc 2 * R.index
      = 2 * (R.relIndex (hasseUnitSubgroup H) * (hasseUnitSubgroup H).index) := by rw [hmul_idx]
    _ = (hasseUnitSubgroup H).index * (2 * R.relIndex (hasseUnitSubgroup H)) := by ring
    _ = hasseUnitIndex H * NumberField.Units.torsionOrder H := by rw [h2_rel]; rfl

/-- Under `smoothIntUnits H T` torsion-free, every integral `T`-smooth unit of a CM field `H`
belongs to the real unit subgroup `(𝓞 H⁺)ˣ`. -/
lemma smoothIntUnits_le_realUnitsSubgroup {H : Type} [Field H] [NumberField H] [IsCMField H]
    {T : Set (FinPlace H)}
    (hT_star : ∀ w, w ∈ T ↔ star w ∈ T)
    (hsmooth : ∀ u : (𝓞 H)ˣ, IsOfFinOrder u → u ∈ smoothIntUnits H T → u = 1) :
    smoothIntUnits H T ≤ realUnitsSubgroup H := by
  intro u hu
  let F := maximalRealSubfield H
  let su : (𝓞 H)ˣ := unitStarEquiv H u
  have hsu_mem : su ∈ smoothIntUnits H T := by
    intro w hw
    have h1 : (u : 𝓞 H) - 1 ∈ (star w).asIdeal := hu (star w) ((hT_star w).1 hw)
    have h2 : star ((u : 𝓞 H) - 1) ∈ w.asIdeal := New.mem_star_place.1 h1
    change star (u : 𝓞 H) - 1 ∈ w.asIdeal
    simpa using h2
  have hratio_mem : u * su⁻¹ ∈ smoothIntUnits H T :=
    (smoothIntUnits H T).mul_mem hu ((smoothIntUnits H T).inv_mem hsu_mem)
  have hratio_fin : IsOfFinOrder (u * su⁻¹) := by
    have hval : ((u * su⁻¹ : (𝓞 H)ˣ) : H) = ((u : 𝓞 H) : H) / star ((u : 𝓞 H) : H) := by
      rw [div_eq_mul_inv]
      change ((u : 𝓞 H) : H) * (((su⁻¹ : (𝓞 H)ˣ) : 𝓞 H) : H) = _
      have hsu_coe : ((su : 𝓞 H) : H) = star ((u : 𝓞 H) : H) := New.coe_star_ringOfIntegers (u : 𝓞 H)
      have hmul1 : ((su : 𝓞 H) : H) * (((su⁻¹ : (𝓞 H)ˣ) : 𝓞 H) : H) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [← hsu_coe, eq_inv_of_mul_eq_one_right hmul1]
    have harch : ∀ φ : H →+* ℂ, ‖φ ((u * su⁻¹ : (𝓞 H)ˣ) : H)‖ = 1 := fun φ ↦ by
      rw [hval, map_div₀, New.map_star_complex, norm_div, norm_star,
        div_self (norm_ne_zero_iff.2 ((map_ne_zero_iff φ φ.injective).2 (by
          intro h0
          have h1 : ((u : 𝓞 H) : H) * (((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H) : H) = 1 := by
            rw [← map_mul, Units.mul_inv, map_one]
          rw [h0, zero_mul] at h1; exact zero_ne_one h1)))]
    obtain ⟨n, hn, hpow⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one H ℂ
      ((u * su⁻¹ : (𝓞 H)ˣ) : 𝓞 H).2 harch
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, Units.ext (Subtype.ext ?_)⟩
    change algebraMap (𝓞 H) H (((u * su⁻¹ : (𝓞 H)ˣ) ^ n : (𝓞 H)ˣ) : 𝓞 H) = 1
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact hpow
  have hratio_one : u * su⁻¹ = 1 := hsmooth _ hratio_fin hratio_mem
  have hsu_eq : su = u := (mul_inv_eq_one.1 hratio_one).symm
  have hu_memF : ((u : 𝓞 H) : H) ∈ F :=
    New.mem_maximalRealSubfield_iff_star_eq.2 <| by
      rw [← New.coe_star_ringOfIntegers (u : 𝓞 H)]
      exact congrArg (fun v : (𝓞 H)ˣ ↦ ((v : 𝓞 H) : H)) hsu_eq
  have huinv_memF : (((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H) : H) ∈ F :=
    New.mem_maximalRealSubfield_iff_star_eq.2 <| by
      rw [← New.coe_star_ringOfIntegers ((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H)]
      have hinv : unitStarEquiv H u⁻¹ = u⁻¹ := by
        rw [map_inv]; exact congrArg Inv.inv hsu_eq
      exact congrArg (fun v : (𝓞 H)ˣ ↦ ((v : 𝓞 H) : H)) hinv
  have isIntF (z : 𝓞 H) (hz : (z : H) ∈ F) : IsIntegral ℤ (⟨(z : H), hz⟩ : F) := by
    obtain ⟨p, hp_mon, hp_ev⟩ := z.2
    refine ⟨p, hp_mon, Subtype.ext ?_⟩
    have h_hom := Polynomial.hom_eval₂ p (algebraMap ℤ F) (algebraMap F H) ⟨(z : H), hz⟩
    have h_comp : (algebraMap F H).comp (algebraMap ℤ F) = algebraMap ℤ H :=
      RingHom.ext fun _ ↦ map_intCast _ _
    rw [h_comp] at h_hom
    exact h_hom.trans hp_ev
  let v : (𝓞 F)ˣ :=
    { val := ⟨⟨((u : 𝓞 H) : H), hu_memF⟩, isIntF (u : 𝓞 H) hu_memF⟩
      inv := ⟨⟨(((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H) : H), huinv_memF⟩, isIntF ((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H) huinv_memF⟩
      val_inv := by
        apply Subtype.ext; apply Subtype.ext
        change ((u : 𝓞 H) : H) * (((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H) : H) = 1
        rw [← map_mul, Units.mul_inv, map_one]
      inv_val := by
        apply Subtype.ext; apply Subtype.ext
        change (((u⁻¹ : (𝓞 H)ˣ) : 𝓞 H) : H) * ((u : 𝓞 H) : H) = 1
        rw [← map_mul, Units.inv_mul, map_one] }
  exact ⟨v, Units.ext (Subtype.ext rfl)⟩

/-- **Exact `S = ∅` CM ray-class number ratio (valid at EVERY prime, including `ℓ = 2`):**
when `smoothIntUnits H T` is torsion-free and `T` is finite and `star`-stable,
`#Cl^T(H) * (Q_H * w_H) * ∏_{v ∈ T⁺} (N v - 1) = 2 * h⁻(H) * #Cl^{T⁺}(H⁺) * ∏_{w ∈ T} (N w - 1)`. -/
theorem card_ideleRayClassGroup_empty_cm_ratio {H : Type} [Field H] [NumberField H] [IsCMField H]
    {T : Set (FinPlace H)} (hT : T.Finite) (hT_star : ∀ w, w ∈ T ↔ star w ∈ T)
    (hsmooth : ∀ u : (𝓞 H)ˣ, IsOfFinOrder u → u ∈ smoothIntUnits H T → u = 1) :
    let F := maximalRealSubfield H
    let π := FinPlace.below F (L := H)
    Nat.card (New.IdeleRayClassGroup H ∅ T) *
        (hasseUnitIndex H * NumberField.Units.torsionOrder H) *
        (∏ v ∈ (hT.image π).toFinset, (v.q - 1)) =
      2 * relativeClassNumber H *
        Nat.card (New.IdeleRayClassGroup F ∅ (π '' T)) *
        (∏ w ∈ hT.toFinset, (w.q - 1)) := by
  intro F π
  let ι : (𝓞 F)ˣ →* (𝓞 H)ˣ := Units.map (algebraMap (𝓞 F) (𝓞 H)).toMonoidHom
  have hι_inj : Function.Injective ι := fun u v huv ↦ by
    apply Units.ext
    exact FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 H) (congrArg Units.val huv)
  have hle : smoothIntUnits H T ≤ realUnitsSubgroup H :=
    smoothIntUnits_le_realUnitsSubgroup hT_star hsmooth
  have hcomap : (smoothIntUnits H T).comap ι = smoothIntUnits F (π '' T) := by
    ext v
    simp only [Subgroup.mem_comap, mem_smoothIntUnits, Set.mem_image]
    constructor
    · rintro hv _ ⟨w, hw, rfl⟩
      have h1 : algebraMap (𝓞 F) (𝓞 H) ((v : 𝓞 F) - 1) ∈ w.asIdeal := by
        simpa [ι, map_sub, map_one] using hv w hw
      exact h1
    · intro hv w hw
      have h1 : (v : 𝓞 F) - 1 ∈ w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 H)) :=
        hv (π w) ⟨w, hw, rfl⟩
      have h2 : algebraMap (𝓞 F) (𝓞 H) ((v : 𝓞 F) - 1) ∈ w.asIdeal := Ideal.mem_comap.1 h1
      simpa [ι, map_sub, map_one] using h2
  have hrel : (smoothIntUnits H T).relIndex (realUnitsSubgroup H) =
      (smoothIntUnits F (π '' T)).index := by
    have hle' : smoothIntUnits H T ≤ ι.range := hle
    have hmap : (smoothIntUnits F (π '' T)).map ι = smoothIntUnits H T := by
      rw [← hcomap, Subgroup.map_comap_eq, inf_eq_right.2 hle']
    rw [← hmap]
    change ((smoothIntUnits F (π '' T)).map ι).relIndex ι.range = _
    rw [← Subgroup.map_top ι, Subgroup.relIndex_map_map_of_injective _ ⊤ hι_inj,
      Subgroup.relIndex_top_right]
  have hidx_eq : (smoothIntUnits H T).index =
      (smoothIntUnits F (π '' T)).index * (realUnitsSubgroup H).index := by
    rw [← hrel]
    exact (Subgroup.relIndex_mul_index hle).symm
  have hH := card_ideleRayClassGroup_mul_unitIndex (K := H) hT
  have hF := card_ideleRayClassGroup_mul_unitIndex (K := F) (hT.image π)
  have h2R := two_mul_index_realUnitsSubgroup H
  have hcl := classNumber_eq_mul_relativeClassNumber H
  have hF_idx_pos : 0 < (smoothIntUnits F (π '' T)).index := by
    have hne : (smoothIntUnits F (π '' T)).index ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hF
      have hpos_rhs : 0 < NumberField.classNumber F * ∏ v ∈ (hT.image π).toFinset, (v.q - 1) :=
        Nat.mul_pos (NumberField.classNumber_pos F)
          (Finset.prod_pos fun v _ ↦ Nat.sub_pos_of_lt v.one_lt_q)
      omega
    exact Nat.pos_of_ne_zero hne
  have hcancel : 0 < NumberField.classNumber F * (smoothIntUnits F (π '' T)).index :=
    Nat.mul_pos (NumberField.classNumber_pos F) hF_idx_pos
  apply Nat.eq_of_mul_eq_mul_left hcancel
  calc (NumberField.classNumber F * (smoothIntUnits F (π '' T)).index) *
        (Nat.card (New.IdeleRayClassGroup H ∅ T) *
          (hasseUnitIndex H * NumberField.Units.torsionOrder H) *
          (∏ v ∈ (hT.image π).toFinset, (v.q - 1)))
      = (Nat.card (New.IdeleRayClassGroup H ∅ T) *
          ((smoothIntUnits F (π '' T)).index * (2 * (realUnitsSubgroup H).index))) *
        (NumberField.classNumber F * ∏ v ∈ (hT.image π).toFinset, (v.q - 1)) := by
          rw [← h2R]; ring
    _ = (2 * (Nat.card (New.IdeleRayClassGroup H ∅ T) * (smoothIntUnits H T).index)) *
        (Nat.card (New.IdeleRayClassGroup F ∅ (π '' T)) * (smoothIntUnits F (π '' T)).index) := by
          rw [hidx_eq, hF]; ring
    _ = (2 * (NumberField.classNumber H * ∏ w ∈ hT.toFinset, (w.q - 1))) *
        (Nat.card (New.IdeleRayClassGroup F ∅ (π '' T)) * (smoothIntUnits F (π '' T)).index) := by
          rw [hH]
    _ = (NumberField.classNumber F * (smoothIntUnits F (π '' T)).index) *
        (2 * relativeClassNumber H * Nat.card (New.IdeleRayClassGroup F ∅ (π '' T)) *
          ∏ w ∈ hT.toFinset, (w.q - 1)) := by
          rw [hcl]; ring

/-! ### Exact `∅ → S` quotient-by-`S`-primes sequence for any number field `K` -/

/-- Valuation homomorphism on `S`-units with ray condition at `T`: sends `x ∈ 𝓞_{K, S, T}ˣ` to
`(ord_w(x))_{w ∈ S}`. -/
def ordOnS (K : Type) [Field K] [NumberField K] (S : Finset (FinPlace K)) (T : Set (FinPlace K)) :
    Additive (CMRay.raySUnits K (↑S) T) →+ (S → ℤ) where
  toFun x w := New.ordAt K w.1 (Additive.ofMul x.toMul.1)
  map_zero' := by ext w; change New.ordAt K w.1 0 = 0; exact map_zero _
  map_add' x y := by
    ext w
    change New.ordAt K w.1 (Additive.ofMul (x.toMul.1 * y.toMul.1)) =
      New.ordAt K w.1 (Additive.ofMul x.toMul.1) + New.ordAt K w.1 (Additive.ofMul y.toMul.1)
    rw [ofMul_mul, map_add]

/-- Valuation homomorphism on the local ray idele subgroup `rayIdeleSubgroup K S T`, reading the
`-log(Valued.v)` exponent at each `w ∈ S`. -/
private def ideleOrdOnS (K : Type) [Field K] [NumberField K] (S : Finset (FinPlace K))
    (T : Set (FinPlace K)) :
    Additive (New.rayIdeleSubgroup K (↑S) T) →+ (S → ℤ) where
  toFun u w := -WithZero.log (Valued.v (u.toMul.1.val w.1))
  map_zero' := by
    ext w
    change -WithZero.log (Valued.v (1 : New.LocField w.1)) = 0
    simp
  map_add' u v := by
    ext w
    have hu0 : Valued.v (u.toMul.1.val w.1) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (New.ideleAt w.1 u.toMul.1).ne_zero
    have hv0 : Valued.v (v.toMul.1.val w.1) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact (New.ideleAt w.1 v.toMul.1).ne_zero
    change -WithZero.log (Valued.v (u.toMul.1.val w.1 * v.toMul.1.val w.1)) =
      -WithZero.log (Valued.v (u.toMul.1.val w.1)) + -WithZero.log (Valued.v (v.toMul.1.val w.1))
    rw [map_mul, WithZero.log_mul hu0 hv0, neg_add]

private lemma ideleOrdOnS_surjective (K : Type) [Field K] [NumberField K]
    (S : Finset (FinPlace K)) {T : Set (FinPlace K)} (hdisj : Disjoint (↑S : Set (FinPlace K)) T) :
    Function.Surjective (ideleOrdOnS K S T) := by
  intro f
  let a : (𝔸f K)ˣ := ∏ w : S, New.locIdele w.1 (New.uniformizer w.1) ^ (f w)
  have ha_mem : a ∈ New.rayIdeleSubgroup K (↑S) T := by
    refine Subgroup.prod_mem _ fun w _ ↦ Subgroup.zpow_mem _ ?_ _
    exact New.locIdele_mem_rayIdeleSubgroup_of_mem_left hdisj w.2 (New.uniformizer w.1)
  refine ⟨Additive.ofMul ⟨a, ha_mem⟩, ?_⟩
  ext w
  change -WithZero.log (Valued.v (a.val w.1)) = f w
  have ha_at : New.ideleAt w.1 a = New.uniformizer w.1 ^ (f w) := by
    change New.ideleAt w.1 (∏ v : S, New.locIdele v.1 (New.uniformizer v.1) ^ (f v)) = _
    rw [map_prod, Finset.prod_eq_single w]
    · rw [map_zpow, New.ideleAt_locIdele]
    · intro v _ hvw
      rw [map_zpow, New.ideleAt_locIdele_of_ne (fun h ↦ hvw (Subtype.ext h.symm)), one_zpow]
    · intro hw; exact absurd (Finset.mem_univ w) hw
  have hval : Valued.v (a.val w.1) = WithZero.exp (-(f w)) := by
    change Valued.v ((New.ideleAt w.1 a : (New.LocField w.1)ˣ) : New.LocField w.1) = _
    rw [ha_at, Units.val_zpow_eq_zpow_val, map_zpow₀, New.v_uniformizer]
    change (WithZero.exp (-1 : ℤ)) ^ (f w) = WithZero.exp (-f w)
    rw [← WithZero.exp_zsmul]
    simp
  rw [hval, WithZero.log_exp, neg_neg]

private lemma ideleOrdOnS_principal (K : Type) [Field K] [NumberField K]
    (S : Finset (FinPlace K)) (T : Set (FinPlace K)) (x : CMRay.raySUnits K (↑S) T) :
    ideleOrdOnS K S T (Additive.ofMul ⟨New.principalIdele x.1, x.2⟩) = ordOnS K S T (Additive.ofMul x) := by
  ext w
  change -WithZero.log (Valued.v ((New.principalIdele x.1).val w.1)) =
    New.ordAt K w.1 (Additive.ofMul x.1)
  have hv : Valued.v ((New.principalIdele x.1).val w.1) = w.1.valuation K (x.1 : K) := by
    change Valued.v (algebraMap K (New.LocField w.1) (x.1 : K)) = _
    exact New.v_algebraMap_eq_valuation (K := K) (x.1 : K)
  rw [hv, ← New.exp_neg_ordAt w.1 x.1, WithZero.log_exp, neg_neg]

/-- **Exact `∅ → S` quotient-by-`S`-primes cardinality formula (any number field `K`, finite
disjoint `S, T`):**
`Nat.card (New.IdeleRayClassGroup K ∅ T) = Nat.card (New.IdeleRayClassGroup K (↑S) T) * (ordOnS K S T).range.index`. -/
theorem card_ideleRayClassGroup_empty_eq_mul_index (K : Type) [Field K] [NumberField K]
    (S : Finset (FinPlace K)) {T : Set (FinPlace K)}
    (hdisj : Disjoint (↑S : Set (FinPlace K)) T) :
    Nat.card (New.IdeleRayClassGroup K ∅ T) =
      Nat.card (New.IdeleRayClassGroup K (↑S) T) * (ordOnS K S T).range.index := by
  have hle_ray : New.rayIdeleSubgroup K ∅ T ≤ New.rayIdeleSubgroup K (↑S) T := fun x hx ↦ by
    rw [New.mem_rayIdeleSubgroup] at hx ⊢
    exact ⟨hx.1, fun w hw ↦ hx.2 w fun h ↦ hw (h.elim False.elim Or.inr)⟩
  let q : New.IdeleRayClassGroup K ∅ T →* New.IdeleRayClassGroup K (↑S) T :=
    QuotientGroup.map _ _ (MonoidHom.id _) (sup_le le_sup_left (hle_ray.trans le_sup_right))
  have hq_surj : Function.Surjective q := fun y ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨QuotientGroup.mk a, rfl⟩
  have hcard_q : Nat.card (New.IdeleRayClassGroup K ∅ T) =
      Nat.card (New.IdeleRayClassGroup K (↑S) T) * Nat.card q.ker := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup q.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q hq_surj).toEquiv] at h1
    exact h1
  rw [hcard_q]
  congr 1
  let φ : Additive (New.rayIdeleSubgroup K (↑S) T) →+ Additive q.ker :=
    { toFun := fun u ↦ Additive.ofMul ⟨QuotientGroup.mk u.toMul.1, by
        change (QuotientGroup.mk u.toMul.1 : New.IdeleRayClassGroup K (↑S) T) = 1
        exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_right u.toMul.2)⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hφ_surj : Function.Surjective φ := by
    intro y
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective y.toMul.1
    have hmem : a ∈ New.principalIdele.range ⊔ New.rayIdeleSubgroup K (↑S) T := by
      have hy1 : q y.toMul.1 = 1 := y.toMul.2
      rw [← ha] at hy1
      exact (QuotientGroup.eq_one_iff a).1 hy1
    obtain ⟨_, ⟨x, rfl⟩, u, hu, rfl⟩ := Subgroup.mem_sup.1 hmem
    refine ⟨Additive.ofMul ⟨u, hu⟩, ?_⟩
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [← ha]
    change (QuotientGroup.mk u : New.IdeleRayClassGroup K ∅ T) =
      QuotientGroup.mk (New.principalIdele x * u)
    rw [QuotientGroup.mk_mul,
      (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left
        (show New.principalIdele x ∈ New.principalIdele.range from ⟨x, rfl⟩)), one_mul]
  let ψ : Additive (New.rayIdeleSubgroup K (↑S) T) →+ ((S → ℤ) ⧸ (ordOnS K S T).range) :=
    (QuotientAddGroup.mk' _).comp (ideleOrdOnS K S T)
  have hψ_surj : Function.Surjective ψ :=
    (QuotientAddGroup.mk'_surjective _).comp (ideleOrdOnS_surjective K S hdisj)
  have hker_eq : φ.ker = ψ.ker := by
    ext u
    simp only [AddMonoidHom.mem_ker, φ, ψ, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range]
    constructor
    · intro hu
      have hu1 : (QuotientGroup.mk u.toMul.1 : New.IdeleRayClassGroup K ∅ T) = 1 :=
        congrArg Subtype.val (Additive.ofMul.injective hu)
      obtain ⟨_, ⟨x, rfl⟩, v, hv, hxv⟩ := Subgroup.mem_sup.1 ((QuotientGroup.eq_one_iff _).1 hu1)
      have hx_mem : New.principalIdele x ∈ New.rayIdeleSubgroup K (↑S) T := by
        have h1 : New.principalIdele x = u.toMul.1 * v⁻¹ := eq_mul_inv_of_mul_eq hxv
        rw [h1]
        exact (New.rayIdeleSubgroup K (↑S) T).mul_mem u.toMul.2
          ((New.rayIdeleSubgroup K (↑S) T).inv_mem (hle_ray hv))
      refine ⟨Additive.ofMul ⟨x, hx_mem⟩, ?_⟩
      rw [← ideleOrdOnS_principal K S T ⟨x, hx_mem⟩]
      ext w
      have hv1 : Valued.v (v.val w.1) = 1 := by
        obtain ⟨_, hvo⟩ := New.mem_rayIdeleSubgroup.1 hv
        by_cases hwt : w.1 ∈ T
        · exact absurd hwt (Set.disjoint_left.1 hdisj w.2)
        · exact hvo w.1 (by simp [hwt])
      have huv : u.toMul.1.val w.1 = (New.principalIdele x).val w.1 * v.val w.1 := by
        rw [← hxv]; rfl
      change -WithZero.log (Valued.v ((New.principalIdele x).val w.1)) =
        -WithZero.log (Valued.v (u.toMul.1.val w.1))
      rw [huv, map_mul, hv1, mul_one]
    · rintro ⟨x, hx⟩
      let v : (𝔸f K)ˣ := u.toMul.1 * (New.principalIdele x.toMul.1)⁻¹
      have hv_rayS : v ∈ New.rayIdeleSubgroup K (↑S) T :=
        (New.rayIdeleSubgroup K (↑S) T).mul_mem u.toMul.2
          ((New.rayIdeleSubgroup K (↑S) T).inv_mem x.toMul.2)
      have hv_ray0 : v ∈ New.rayIdeleSubgroup K ∅ T := by
        rw [New.mem_rayIdeleSubgroup] at hv_rayS ⊢
        refine ⟨hv_rayS.1, fun w hw ↦ ?_⟩
        by_cases hwS : w ∈ S
        · have hx_w : ideleOrdOnS K S T (Additive.ofMul ⟨New.principalIdele x.toMul.1, x.toMul.2⟩) ⟨w, hwS⟩ =
              ideleOrdOnS K S T u ⟨w, hwS⟩ := by
            rw [ideleOrdOnS_principal K S T x.toMul]
            exact congrFun hx ⟨w, hwS⟩
          have heq_log : WithZero.log (Valued.v ((New.principalIdele x.toMul.1).val w)) =
              WithZero.log (Valued.v (u.toMul.1.val w)) :=
            neg_inj.1 hx_w
          have hu0 : Valued.v (u.toMul.1.val w) ≠ 0 :=
            (Valuation.ne_zero_iff Valued.v).2 (New.ideleAt w u.toMul.1).ne_zero
          have hx0 : Valued.v ((New.principalIdele x.toMul.1).val w) ≠ 0 :=
            (Valuation.ne_zero_iff Valued.v).2 (New.ideleAt w (New.principalIdele x.toMul.1)).ne_zero
          have heq_v : Valued.v (u.toMul.1.val w) =
              Valued.v ((New.principalIdele x.toMul.1).val w) := by
            rw [← WithZero.exp_log hu0, ← WithZero.exp_log hx0, heq_log]
          have hv_at : v.val w = u.toMul.1.val w * ((New.principalIdele x.toMul.1).val w)⁻¹ := by
            change (New.ideleAt w (u.toMul.1 * (New.principalIdele x.toMul.1)⁻¹) : New.LocField w) = _
            rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
            rfl
          rw [hv_at, map_mul, map_inv₀, heq_v, mul_inv_cancel₀ hx0]
        · exact hv_rayS.2 w fun h ↦ hw (h.elim (fun hS ↦ absurd hS hwS) Or.inr)
      apply Additive.toMul.injective
      apply Subtype.ext
      change (QuotientGroup.mk u.toMul.1 : New.IdeleRayClassGroup K ∅ T) = 1
      refine (QuotientGroup.eq_one_iff _).2 ?_
      have hdecomp : u.toMul.1 = New.principalIdele x.toMul.1 * v := by
        dsimp only [v]
        rw [mul_comm (u.toMul.1), ← mul_assoc, mul_inv_cancel, one_mul]
      rw [hdecomp]
      exact Subgroup.mul_mem _
        (Subgroup.mem_sup_left (show New.principalIdele x.toMul.1 ∈ New.principalIdele.range from ⟨x.toMul.1, rfl⟩))
        (Subgroup.mem_sup_right hv_ray0)
  have h_equiv : Additive q.ker ≃+ ((S → ℤ) ⧸ (ordOnS K S T).range) :=
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj).symm.trans <|
      (QuotientAddGroup.quotientAddEquivOfEq hker_eq).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj)
  rw [← Nat.card_congr Additive.toMul, Nat.card_congr h_equiv.toEquiv]
  rfl

/-- At any `cmConjugation`-fixed finite place `w` of a CM field `H` over `F = maximalRealSubfield H`,
`ord_w(algebraMap F H x) = e(w / π w) * ord_{π w}(x)`. -/
lemma ordAt_algebraMap_fixed_eq_ramificationIdx_mul {H k : Type} [Field H] [NumberField H]
    [IsCMField H] [Field k] [IsTotallyReal k] [Algebra k H]
    {w : FinPlace H} (hw : New.OddPart.RitterWeiss.Tate.cmConjugation k H • w = w)
    (x : (maximalRealSubfield H)ˣ) :
    let F := maximalRealSubfield H
    New.ordAt H w (Additive.ofMul (x.map (maximalRealSubfield H).subtype)) =
      (w.asIdeal.ramificationIdx (𝓞 F) : ℤ) *
        New.ordAt F (w.below F) (Additive.ofMul x) := by
  intro F
  let v := w.below F
  have hpow2 := CMRay.fixed_finitePlace_apply hw (x : F)
  have hef : w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) = 2 := by
    have h := w.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F)
    rw [CMRay.fixed_place_fibre hw, Set.ncard_singleton, one_mul,
      Algebra.IsQuadraticExtension.finrank_eq_two] at h
    exact h
  have hqw : w.q = v.q ^ (w.asIdeal.inertiaDeg (𝓞 F)) := q_eq_pow_inertiaDeg_below w
  have hfp_eq (K : Type) [Field K] [NumberField K] (u : FinPlace K) (a : Kˣ) :
      FinitePlace.equivHeightOneSpectrum.symm u (a : K) =
        (u.q : ℝ) ^ (-New.ordAt K u (Additive.ofMul a)) := by
    rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding,
      NumberField.HeightOneSpectrum.adicAbv_def, ← New.exp_neg_ordAt u a,
      WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero u) WithZero.exp_ne_zero]
    simp [FinPlace.q, zpow_neg]
  have hval_eq : (v.q : ℝ) ^ (-(w.asIdeal.inertiaDeg (𝓞 F) : ℤ) *
        New.ordAt H w (Additive.ofMul (x.map (maximalRealSubfield H).subtype))) =
      (v.q : ℝ) ^ (-(2 : ℤ) * New.ordAt F v (Additive.ofMul x)) := by
    have hL := hfp_eq H w (x.map (maximalRealSubfield H).subtype)
    have hR := hfp_eq F v x
    have hLR : (w.q : ℝ) ^ (-New.ordAt H w (Additive.ofMul (x.map (maximalRealSubfield H).subtype))) =
        ((v.q : ℝ) ^ (-New.ordAt F v (Additive.ofMul x))) ^ 2 := by
      rw [← hL, ← hR]
      exact hpow2
    rw [hqw, Nat.cast_pow, ← zpow_natCast (v.q : ℝ), ← zpow_mul, ← zpow_natCast _ 2, ← zpow_mul] at hLR
    simpa [mul_comm, mul_neg, neg_mul] using hLR
  have hv_gt1 : (1 : ℝ) < (v.q : ℝ) := by exact_mod_cast v.one_lt_q
  have hexp_eq : -(w.asIdeal.inertiaDeg (𝓞 F) : ℤ) *
        New.ordAt H w (Additive.ofMul (x.map (maximalRealSubfield H).subtype)) =
      -(2 : ℤ) * New.ordAt F v (Additive.ofMul x) := by
    have hlog := congrArg Real.log hval_eq
    rw [Real.log_zpow, Real.log_zpow] at hlog
    have hlog_ne : Real.log (v.q : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hv_gt1)
    have hreal : ((-(w.asIdeal.inertiaDeg (𝓞 F) : ℤ) *
        New.ordAt H w (Additive.ofMul (x.map (maximalRealSubfield H).subtype)) : ℤ) : ℝ) =
        ((-(2 : ℤ) * New.ordAt F v (Additive.ofMul x) : ℤ) : ℝ) := by
      have := mul_right_cancel₀ hlog_ne hlog
      push_cast at this ⊢
      exact this
    exact_mod_cast hreal
  have hf_pos : (w.asIdeal.inertiaDeg (𝓞 F) : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.2 (w.asIdeal.inertiaDeg_pos (𝓞 F)).ne'
  have hef_z : (w.asIdeal.ramificationIdx (𝓞 F) : ℤ) *
      (w.asIdeal.inertiaDeg (𝓞 F) : ℤ) = 2 := by exact_mod_cast hef
  have hmul : (w.asIdeal.inertiaDeg (𝓞 F) : ℤ) *
        New.ordAt H w (Additive.ofMul (x.map (maximalRealSubfield H).subtype)) =
      (w.asIdeal.inertiaDeg (𝓞 F) : ℤ) *
        ((w.asIdeal.ramificationIdx (𝓞 F) : ℤ) *
          New.ordAt F v (Additive.ofMul x)) := by
    calc (w.asIdeal.inertiaDeg (𝓞 F) : ℤ) *
          New.ordAt H w (Additive.ofMul (x.map (maximalRealSubfield H).subtype))
        = -(-(w.asIdeal.inertiaDeg (𝓞 F) : ℤ) *
          New.ordAt H w (Additive.ofMul (x.map (maximalRealSubfield H).subtype))) := by ring
      _ = 2 * New.ordAt F v (Additive.ofMul x) := by rw [hexp_eq]; ring
      _ = ((w.asIdeal.ramificationIdx (𝓞 F) : ℤ) * (w.asIdeal.inertiaDeg (𝓞 F) : ℤ)) *
          New.ordAt F v (Additive.ofMul x) := by rw [hef_z]
      _ = _ := by ring
  exact mul_left_cancel₀ hf_pos hmul

/-- **Index comparison of `ordOnS` between `H` and `H⁺` on `cmConjugation`-fixed places `U`:**
`[ℤ^U : ord_U(𝓞_{H,U,T}ˣ)] = 2 ^ (#U_ram) * [ℤ^{U⁺} : ord_{U⁺}(𝓞_{H⁺,U⁺,T⁺}ˣ)]`. -/
theorem index_ordOnS_cm_fixed_eq {H k : Type} [Field H] [NumberField H] [IsCMField H]
    [Field k] [IsTotallyReal k] [Algebra k H]
    (U : Finset (FinPlace H))
    (hU : ∀ (g : H ≃ₐ[k] H) w, w ∈ U → g • w ∈ U)
    (hfix : ∀ w ∈ U, New.OddPart.RitterWeiss.Tate.cmConjugation k H • w = w)
    {T : Set (FinPlace H)}
    (hT : ∀ (g : H ≃ₐ[k] H) w, w ∈ T → g • w ∈ T)
    (hsmooth : ∀ ζ : Hˣ, IsOfFinOrder ζ → ζ ∈ New.smoothUnits H T → ζ = 1) :
    let F := maximalRealSubfield H
    let π := FinPlace.below F (L := H)
    (ordOnS H U T).range.index =
      2 ^ (U.filter fun w ↦ w.asIdeal.ramificationIdx (𝓞 F) = 2).card *
      (ordOnS F (U.image π) (π '' T)).range.index := by
  intro F π
  let eIdx (w : FinPlace H) : ℕ := w.asIdeal.ramificationIdx (𝓞 F)
  have heIdx_val (w : FinPlace H) (hw : w ∈ U) : eIdx w = 1 ∨ eIdx w = 2 := by
    have h := w.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F)
    rw [CMRay.fixed_place_fibre (hfix w hw), Set.ncard_singleton, one_mul,
      Algebra.IsQuadraticExtension.finrank_eq_two] at h
    have hdvd : eIdx w ∣ 2 := ⟨w.asIdeal.inertiaDeg (𝓞 F), h.symm⟩
    exact (Nat.dvd_prime Nat.prime_two).1 hdvd
  have hprod_e : ∏ w ∈ U, eIdx w = 2 ^ (U.filter fun w ↦ eIdx w = 2).card := by
    rw [← Finset.prod_filter_mul_prod_filter_not U (fun w ↦ eIdx w = 2)]
    have h1 : ∏ w ∈ U.filter (fun w ↦ eIdx w = 2), eIdx w =
        2 ^ (U.filter fun w ↦ eIdx w = 2).card := by
      rw [Finset.prod_congr rfl fun w hw ↦ (Finset.mem_filter.1 hw).2, Finset.prod_const]
    have h2 : ∏ w ∈ U.filter (fun w ↦ ¬ eIdx w = 2), eIdx w = 1 :=
      Finset.prod_eq_one fun w hw ↦
        (heIdx_val w (Finset.mem_filter.1 hw).1).resolve_right (Finset.mem_filter.1 hw).2
    rw [h1, h2, mul_one]
  let eU : U ≃ U.image π :=
    Equiv.ofBijective (fun w : U ↦ ⟨π w.1, Finset.mem_image_of_mem π w.2⟩) ⟨by
      intro w₁ w₂ h
      have hmem : w₂.1 ∈ {u : FinPlace H | π u = π w₁.1} := (congrArg Subtype.val h).symm
      rw [CMRay.fixed_place_fibre (hfix w₁.1 w₁.2)] at hmem
      exact Subtype.ext (Set.mem_singleton_iff.1 hmem).symm, by
      rintro ⟨v, hv⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
      exact ⟨⟨w, hw⟩, rfl⟩⟩
  let M : (U.image π → ℤ) →+ (U → ℤ) :=
    { toFun := fun f w ↦ (eIdx w.1 : ℤ) * f (eU w)
      map_zero' := by ext w; simp
      map_add' := fun f g ↦ by ext w; simp [mul_add] }
  have hM_inj : Function.Injective M := fun f₁ f₂ h ↦ by
    ext v
    obtain ⟨w, rfl⟩ := eU.surjective v
    have hw := congrFun h w
    have he_ne : (eIdx w.1 : ℤ) ≠ 0 := by
      rcases heIdx_val w.1 w.2 with h1 | h2
      · simp [h1]
      · simp [h2]
    exact mul_left_cancel₀ he_ne hw
  have hS_coe : (↑(U.image π) : Set (FinPlace F)) = π '' (↑U : Set (FinPlace H)) := by
    simp [Finset.coe_image]
  let eUnits : CMRay.raySUnits F (↑(U.image π)) (π '' T) ≃* CMRay.raySUnits H (↑U) T :=
    (MulEquiv.subgroupCongr (by rw [hS_coe])).trans (CMRay.raySUnitEquiv hU hT hfix hsmooth)
  have hrange : (ordOnS H U T).range = (ordOnS F (U.image π) (π '' T)).range.map M := by
    ext f
    simp only [AddMonoidHom.mem_range, AddSubgroup.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨ordOnS F (U.image π) (π '' T) (Additive.ofMul (eUnits.symm x.toMul)),
        ⟨Additive.ofMul (eUnits.symm x.toMul), rfl⟩, ?_⟩
      ext w
      change (eIdx w.1 : ℤ) * New.ordAt F (π w.1) (Additive.ofMul (eUnits.symm x.toMul).1) =
        New.ordAt H w.1 (Additive.ofMul x.toMul.1)
      have hx : ((eUnits.symm x.toMul).1.map (maximalRealSubfield H).subtype : Hˣ) = x.toMul.1 := by
        have h1 := eUnits.apply_symm_apply x.toMul
        exact congrArg Subtype.val h1
      rw [← hx, ordAt_algebraMap_fixed_eq_ramificationIdx_mul (hfix w.1 w.2)]
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      refine ⟨Additive.ofMul (eUnits y.toMul), ?_⟩
      ext w
      change New.ordAt H w.1 (Additive.ofMul (y.toMul.1.map (maximalRealSubfield H).subtype)) =
        (eIdx w.1 : ℤ) * New.ordAt F (π w.1) (Additive.ofMul y.toMul.1)
      exact ordAt_algebraMap_fixed_eq_ramificationIdx_mul (hfix w.1 w.2) y.toMul.1
  have hM_index : M.range.index = ∏ w ∈ U, eIdx w := by
    let qM : (U → ℤ) →+ (∀ w : U, ZMod (eIdx w.1)) :=
      { toFun := fun g w ↦ (g w : ZMod (eIdx w.1))
        map_zero' := by ext w; simp
        map_add' := fun a b ↦ by ext w; simp }
    have hqM_surj : Function.Surjective qM := fun y ↦ by
      have hne (w : U) : NeZero (eIdx w.1) := by
        rcases heIdx_val w.1 w.2 with h1 | h2 <;> exact ⟨by omega⟩
      refine ⟨fun w ↦ ((y w).val : ℤ), ?_⟩
      ext w
      change (((y w).val : ℤ) : ZMod (eIdx w.1)) = y w
      simp
    have hqM_ker : qM.ker = M.range := by
      ext g
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, funext_iff, Pi.zero_apply]
      constructor
      · intro hg
        have hdvd : ∀ w : U, (eIdx w.1 : ℤ) ∣ g w := fun w ↦
          (ZMod.intCast_zmod_eq_zero_iff_dvd (g w) (eIdx w.1)).1 (hg w)
        choose c hc using hdvd
        refine ⟨fun v ↦ c (eU.symm v), fun w ↦ ?_⟩
        change (eIdx w.1 : ℤ) * c (eU.symm (eU w)) = g w
        rw [eU.symm_apply_apply, ← hc w]
      · rintro ⟨f, hf⟩ w
        change (g w : ZMod (eIdx w.1)) = 0
        rw [← hf w]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨f (eU w), rfl⟩
    rw [AddSubgroup.index, ← hqM_ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective qM hqM_surj).toEquiv,
      Nat.card_pi]
    have hcard_zmod (w : U) : Nat.card (ZMod (eIdx w.1)) = eIdx w.1 := by
      have : NeZero (eIdx w.1) := by
        rcases heIdx_val w.1 w.2 with h1 | h2 <;> exact ⟨by omega⟩
      rw [Nat.card_eq_fintype_card, ZMod.card]
    simp_rw [hcard_zmod]
    exact Finset.prod_coe_sort U eIdx
  rw [hrange, ← hprod_e, ← hM_index]
  have hle_M : (ordOnS F (U.image π) (π '' T)).range.map M ≤ M.range := by
    rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  have hrel_M : ((ordOnS F (U.image π) (π '' T)).range.map M).relIndex M.range =
      (ordOnS F (U.image π) (π '' T)).range.index := by
    rw [← AddSubgroup.map_top M, AddSubgroup.relIndex_map_map_of_injective _ ⊤ hM_inj,
      AddSubgroup.relIndex_top_right]
  rw [← AddSubgroup.relIndex_mul_index hle_M, hrel_M, mul_comm]

/-- **Exact `S = U` (`cmFixedPlaces`) CM ray-class number ratio (valid at EVERY prime, incl. `ℓ = 2`):**
`#Cl_U^T(H) * 2 ^ #U_ram * (Q_H * w_H) * ∏_{v ∈ T⁺} (N v - 1) = 2 * h⁻(H) * #Cl_{U⁺}^{T⁺}(H⁺) * ∏_{w ∈ T} (N w - 1)`. -/
theorem card_ideleRayClassGroup_fixed_cm_ratio {H k : Type} [Field H] [NumberField H] [IsCMField H]
    [Field k] [IsTotallyReal k] [Algebra k H]
    (U : Finset (FinPlace H))
    (hU : ∀ (g : H ≃ₐ[k] H) w, w ∈ U → g • w ∈ U)
    (hfix : ∀ w ∈ U, New.OddPart.RitterWeiss.Tate.cmConjugation k H • w = w)
    {T : Set (FinPlace H)} (hT_fin : T.Finite)
    (hT : ∀ (g : H ≃ₐ[k] H) w, w ∈ T → g • w ∈ T)
    (hdisj : Disjoint (↑U : Set (FinPlace H)) T)
    (hsmooth : ∀ ζ : Hˣ, IsOfFinOrder ζ → ζ ∈ New.smoothUnits H T → ζ = 1) :
    let F := maximalRealSubfield H
    let π := FinPlace.below F (L := H)
    Nat.card (New.IdeleRayClassGroup H (↑U) T) *
        2 ^ (U.filter fun w ↦ w.asIdeal.ramificationIdx (𝓞 F) = 2).card *
        (hasseUnitIndex H * NumberField.Units.torsionOrder H) *
        (∏ v ∈ (hT_fin.image π).toFinset, (v.q - 1)) =
      2 * relativeClassNumber H *
        Nat.card (New.IdeleRayClassGroup F (π '' ↑U) (π '' T)) *
        (∏ w ∈ hT_fin.toFinset, (w.q - 1)) := by
  intro F π
  have hT_star : ∀ w, w ∈ T ↔ star w ∈ T := fun w ↦ by
    have hsmul (u : FinPlace H) :
        New.OddPart.RitterWeiss.Tate.cmConjugation k H • u = star u := by
      have h1 := GroundTheory.Global.AdeleBaseChange.comapPrime_eq_inv_smul
        (New.OddPart.RitterWeiss.Tate.cmConjugation k H) u
      have hinv : (New.OddPart.RitterWeiss.Tate.cmConjugation k H)⁻¹ =
          New.OddPart.RitterWeiss.Tate.cmConjugation k H :=
        inv_eq_of_mul_eq_one_left New.OddPart.RitterWeiss.Tate.cmConjugation_sq
      rw [hinv] at h1
      exact h1.symm
    constructor
    · intro hw; rw [← hsmul]; exact hT _ w hw
    · intro hw; rw [← star_star w, ← hsmul]; exact hT _ (star w) hw
  have hsmooth_int : ∀ u : (𝓞 H)ˣ, IsOfFinOrder u → u ∈ smoothIntUnits H T → u = 1 := by
    intro u hfin hu
    let ζ : Hˣ := Units.map (algebraMap (𝓞 H) H).toMonoidHom u
    have hζ_mem : ζ ∈ New.smoothUnits H T := fun w hw ↦ by
      have h1 : (u : 𝓞 H) - 1 ∈ w.asIdeal := hu w hw
      have h2 : (ζ : H) - 1 = algebraMap (𝓞 H) H ((u : 𝓞 H) - 1) := by simp [ζ]
      rw [h2, HeightOneSpectrum.valuation_of_algebraMap]
      exact (HeightOneSpectrum.intValuation_lt_one_iff_mem w _).2 h1
    have hζ_fin : IsOfFinOrder ζ := by
      obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
      exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [← map_pow, hp, map_one]⟩
    have hζ1 : ζ = 1 := hsmooth ζ hζ_fin hζ_mem
    apply Units.ext
    exact FaithfulSMul.algebraMap_injective (𝓞 H) H (congrArg Units.val hζ1)
  have hempty := card_ideleRayClassGroup_empty_cm_ratio hT_fin hT_star hsmooth_int
  have hdisj_F : Disjoint (↑(U.image π) : Set (FinPlace F)) (π '' T) := by
    rw [Set.disjoint_left]
    rintro v hvU ⟨w, hwT, rfl⟩
    obtain ⟨u, huU, hu_eq⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hvU)
    have hw_mem : w ∈ {y : FinPlace H | π y = π u} := hu_eq.symm
    rw [CMRay.fixed_place_fibre (hfix u huU)] at hw_mem
    have hwu : w = u := Set.mem_singleton_iff.1 hw_mem
    exact Set.disjoint_left.1 hdisj (hwu ▸ huU) hwT
  have hH_quot := card_ideleRayClassGroup_empty_eq_mul_index H U hdisj
  have hF_quot := card_ideleRayClassGroup_empty_eq_mul_index F (U.image π) hdisj_F
  have hidx := index_ordOnS_cm_fixed_eq U hU hfix hT hsmooth
  have hF_idx_pos : 0 < (ordOnS F (U.image π) (π '' T)).range.index := by
    have : Finite (New.IdeleRayClassGroup F ∅ (π '' T)) := New.finite_ideleRayClassGroup (hT_fin.image π)
    have hne : (ordOnS F (U.image π) (π '' T)).range.index ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hF_quot
      exact Nat.card_pos.ne' hF_quot
    exact Nat.pos_of_ne_zero hne
  have hcoe_img : (↑(U.image π) : Set (FinPlace F)) = π '' (↑U : Set (FinPlace H)) := by
    simp [Finset.coe_image]
  have hcard_coe : Nat.card (New.IdeleRayClassGroup F (↑(U.image π)) (π '' T)) =
      Nat.card (New.IdeleRayClassGroup F (π '' ↑U) (π '' T)) := by
    rw [hcoe_img]
  rw [hcard_coe] at hF_quot
  apply Nat.eq_of_mul_eq_mul_right hF_idx_pos
  calc Nat.card (New.IdeleRayClassGroup H (↑U) T) *
          2 ^ (U.filter fun w ↦ w.asIdeal.ramificationIdx (𝓞 F) = 2).card *
          (hasseUnitIndex H * NumberField.Units.torsionOrder H) *
          (∏ v ∈ (hT_fin.image π).toFinset, (v.q - 1)) *
          (ordOnS F (U.image π) (π '' T)).range.index
      = (Nat.card (New.IdeleRayClassGroup H (↑U) T) * (ordOnS H U T).range.index) *
          (hasseUnitIndex H * NumberField.Units.torsionOrder H) *
          (∏ v ∈ (hT_fin.image π).toFinset, (v.q - 1)) := by
            rw [hidx]; ring
    _ = Nat.card (New.IdeleRayClassGroup H ∅ T) *
          (hasseUnitIndex H * NumberField.Units.torsionOrder H) *
          (∏ v ∈ (hT_fin.image π).toFinset, (v.q - 1)) := by
            rw [← hH_quot]
    _ = 2 * relativeClassNumber H *
          Nat.card (New.IdeleRayClassGroup F ∅ (π '' T)) *
          (∏ w ∈ hT_fin.toFinset, (w.q - 1)) := hempty
    _ = 2 * relativeClassNumber H *
          Nat.card (New.IdeleRayClassGroup F (π '' ↑U) (π '' T)) *
          (∏ w ∈ hT_fin.toFinset, (w.q - 1)) *
          (ordOnS F (U.image π) (π '' T)).range.index := by
            rw [hF_quot]; ring

/-- **Exact unconditional `ℕ` cone-order identity for `cmFixedPlaces` (DKSW Lemma 2.12–2.13,
zero regulator determinants!):**
`Nat.card (M / (1+c)M) * (Q_H * w_H) * ∏_{v ∈ T⁺} (N v - 1) = 2 ^ (#U_inert + [H⁺ : ℚ]) * h⁻(H) * ∏_{w ∈ T} (N w - 1)`. -/
theorem card_cm_fixed_cone_mul_eq {H k : Type} [Field H] [NumberField H] [IsCMField H]
    [Field k] [NumberField k] [IsTotallyReal k] [Algebra k H]
    (B : Finset (FinPlace H))
    (hB : ∀ (g : H ≃ₐ[k] H) w, w ∈ B → g • w ∈ B)
    (w₀ : InfinitePlace H)
    (T : Set (FinPlace H)) (hT_fin : T.Finite)
    (hT : ∀ (g : H ≃ₐ[k] H) w, w ∈ T → g • w ∈ T)
    (hdisj : Disjoint (↑B : Set (FinPlace H)) T)
    (hsmooth : ∀ ζ : Hˣ, IsOfFinOrder ζ → ζ ∈ New.smoothUnits H T → ζ = 1)
    (z : New.Z2 (New.OddPart.RitterWeiss.Tate.galoisClassRep k H))
    (p : ∀ j, New.Z2 (New.OddPart.RitterWeiss.Tate.orbitLocalRep (F := k)
      (New.OddPart.RitterWeiss.Tate.cmFixedPlaces k B) (Finset.univ : Finset (InfinitePlace H))
      (Sum.inr ⟨w₀, Finset.mem_univ w₀⟩) j))
    (h : ∀ j, New.OddPart.RitterWeiss.Tate.CompatibleClasses (p j) z
      (New.OddPart.RitterWeiss.Tate.subgroupIncl
        (New.OddPart.RitterWeiss.Tate.orbitDecomposition (F := k)
          (New.OddPart.RitterWeiss.Tate.cmFixedPlaces k B) (Finset.univ : Finset (InfinitePlace H))
          (Sum.inr ⟨w₀, Finset.mem_univ w₀⟩) j))
      (New.OddPart.RitterWeiss.Tate.orbitEmbedding (F := k)
        (New.OddPart.RitterWeiss.Tate.cmFixedPlaces k B) (Finset.univ : Finset (InfinitePlace H))
        (Sum.inr ⟨w₀, Finset.mem_univ w₀⟩) j)) :
    let F := maximalRealSubfield H
    let π := FinPlace.below F (L := H)
    let U := New.OddPart.RitterWeiss.Tate.cmFixedPlaces k B
    let u := New.OddPart.RitterWeiss.Tate.cmFixedResidualCoefficient B hB T hT
    let M := New.OddPart.RitterWeiss.Tate.AssembledModule z
      (New.OddPart.RitterWeiss.Tate.orbitDecomposition (F := k) U (Finset.univ : Finset (InfinitePlace H))
        (Sum.inr ⟨w₀, Finset.mem_univ w₀⟩)) p
      (New.OddPart.RitterWeiss.Tate.orbitEmbedding (F := k) U (Finset.univ : Finset (InfinitePlace H))
        (Sum.inr ⟨w₀, Finset.mem_univ w₀⟩)) h u
    Nat.card (M ⧸ New.OddPart.RitterWeiss.Tate.normImage
          (New.OddPart.RitterWeiss.Tate.cmConjugation k H) M) *
        (hasseUnitIndex H * NumberField.Units.torsionOrder H) *
        (∏ v ∈ (hT_fin.image π).toFinset, (v.q - 1)) =
      2 ^ ((U.filter fun w ↦ w.asIdeal.ramificationIdx (𝓞 F) = 1).card +
            Module.finrank ℚ F) *
        relativeClassNumber H *
        (∏ w ∈ hT_fin.toFinset, (w.q - 1)) := by
  intro F π U u M
  have hU_stable := New.OddPart.RitterWeiss.Tate.cmFixedPlaces_stable B hB
  have hU_fix : ∀ w ∈ U, New.OddPart.RitterWeiss.Tate.cmConjugation k H • w = w :=
    fun w hw ↦ (Finset.mem_filter.1 hw).2
  have hdisj_U : Disjoint (↑U : Set (FinPlace H)) T :=
    hdisj.mono_left fun w hw ↦ (Finset.mem_filter.1 hw).1
  have hcone := New.OddPart.RitterWeiss.Tate.cm_fixed_cone_class_number B hB w₀ T hT hdisj hT_fin
    hsmooth z p h
  have hratio := card_ideleRayClassGroup_fixed_cm_ratio U hU_stable hU_fix hT_fin hT hdisj_U hsmooth
  let U_ram := U.filter fun w ↦ w.asIdeal.ramificationIdx (𝓞 F) = 2
  let U_inert := U.filter fun w ↦ w.asIdeal.ramificationIdx (𝓞 F) = 1
  have hU_split : U_ram.card + U_inert.card = U.card := by
    have hnot : U.filter (fun w ↦ ¬ w.asIdeal.ramificationIdx (𝓞 F) = 2) = U_inert := by
      ext w
      simp only [U_inert, Finset.mem_filter, and_congr_right_iff]
      intro hw
      have h := w.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F)
      rw [CMRay.fixed_place_fibre (hU_fix w hw), Set.ncard_singleton, one_mul,
        Algebra.IsQuadraticExtension.finrank_eq_two] at h
      have hdvd : w.asIdeal.ramificationIdx (𝓞 F) ∣ 2 :=
        ⟨w.asIdeal.inertiaDeg (𝓞 F), h.symm⟩
      rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h1 | h2
      · simp [h1]
      · simp [h2]
    rw [← hnot]
    exact Finset.card_filter_add_card_filter_not _
  have hinf_card : Fintype.card (InfinitePlace H) = Module.finrank ℚ F := by
    rw [Fintype.card_congr (cmInfinitePlaceEquiv H)]
    symm
    simp [F, ← NumberField.InfinitePlace.sum_mult_eq]
  have hinf_pos : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have hpow2 : 2 * 2 ^ (U.card + Fintype.card (InfinitePlace H) - 1) =
      2 ^ U_ram.card * 2 ^ (U_inert.card + Module.finrank ℚ F) := by
    rw [hinf_card, ← pow_succ', ← pow_add]
    congr 1
    omega
  let : Finite (New.IdeleRayClassGroup F (π '' ↑U) (π '' T)) :=
    New.finite_ideleRayClassGroup (hT_fin.image π)
  have hpos : 0 < Nat.card (New.IdeleRayClassGroup F (π '' ↑U) (π '' T)) * 2 ^ U_ram.card :=
    Nat.mul_pos Nat.card_pos (by positivity)
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc (Nat.card (New.IdeleRayClassGroup F (π '' ↑U) (π '' T)) * 2 ^ U_ram.card) *
        (Nat.card (M ⧸ New.OddPart.RitterWeiss.Tate.normImage
            (New.OddPart.RitterWeiss.Tate.cmConjugation k H) M) *
          (hasseUnitIndex H * NumberField.Units.torsionOrder H) *
          (∏ v ∈ (hT_fin.image π).toFinset, (v.q - 1)))
      = (Nat.card (M ⧸ New.OddPart.RitterWeiss.Tate.normImage
            (New.OddPart.RitterWeiss.Tate.cmConjugation k H) M) *
          Nat.card (New.IdeleRayClassGroup F (π '' ↑U) (π '' T))) *
        (2 ^ U_ram.card * (hasseUnitIndex H * NumberField.Units.torsionOrder H) *
          (∏ v ∈ (hT_fin.image π).toFinset, (v.q - 1))) := by ring
    _ = (Nat.card (New.IdeleRayClassGroup H (↑U) T) *
          2 ^ (U.card + Fintype.card (InfinitePlace H) - 1)) *
        (2 ^ U_ram.card * (hasseUnitIndex H * NumberField.Units.torsionOrder H) *
          (∏ v ∈ (hT_fin.image π).toFinset, (v.q - 1))) := by
            rw [hcone]
    _ = 2 ^ (U.card + Fintype.card (InfinitePlace H) - 1) *
        (Nat.card (New.IdeleRayClassGroup H (↑U) T) * 2 ^ U_ram.card *
          (hasseUnitIndex H * NumberField.Units.torsionOrder H) *
          (∏ v ∈ (hT_fin.image π).toFinset, (v.q - 1))) := by ring
    _ = 2 ^ (U.card + Fintype.card (InfinitePlace H) - 1) *
        (2 * relativeClassNumber H *
          Nat.card (New.IdeleRayClassGroup F (π '' ↑U) (π '' T)) *
          (∏ w ∈ hT_fin.toFinset, (w.q - 1))) := by
            rw [hratio]
    _ = (2 * 2 ^ (U.card + Fintype.card (InfinitePlace H) - 1)) *
        (Nat.card (New.IdeleRayClassGroup F (π '' ↑U) (π '' T)) *
          relativeClassNumber H * (∏ w ∈ hT_fin.toFinset, (w.q - 1))) := by ring
    _ = (Nat.card (New.IdeleRayClassGroup F (π '' ↑U) (π '' T)) * 2 ^ U_ram.card) *
        (2 ^ (U_inert.card + Module.finrank ℚ F) * relativeClassNumber H *
          (∏ w ∈ hT_fin.toFinset, (w.q - 1))) := by
            rw [hpow2]; ring

end AllPrimesCMRayRatio

/-! ## Part 2: Ramified-or-unramified inert depletion & unconditional DKSW Lemma 2.12–2.13 -/

section RamifiedInertDepletionAndDyadicH5

private lemma q_comap_ringEquiv {K : Type} [Field K] [NumberField K] (w : FinPlace K) (σ : K ≃+* K) :
    (w.comap σ.toRingHom).q = w.q := by
  let eO : 𝓞 K ≃+* 𝓞 K := NumberField.RingOfIntegers.mapRingEquiv σ
  have heq : w.asIdeal = (w.comap σ.toRingHom).asIdeal.map (eO : 𝓞 K →+* 𝓞 K) := by
    ext x
    rw [Ideal.mem_map_iff_of_surjective (eO : 𝓞 K →+* 𝓞 K) eO.surjective]
    constructor
    · intro hx
      refine ⟨eO.symm x, ?_, eO.apply_symm_apply x⟩
      change eO (eO.symm x) ∈ w.asIdeal
      rwa [eO.apply_symm_apply]
    · rintro ⟨y, hy, rfl⟩
      exact hy
  have eQ : (𝓞 K ⧸ (w.comap σ.toRingHom).asIdeal) ≃+* (𝓞 K ⧸ w.asIdeal) :=
    Ideal.quotientEquiv _ _ eO heq
  change Ideal.absNorm (w.comap σ.toRingHom).asIdeal = Ideal.absNorm w.asIdeal
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
  exact Nat.card_congr eQ.toEquiv

/-- Helper: in a finite Galois CM extension `H / F₀` cut out by `U ≤ Gal(Ω / F₀)` with complex
conjugation `c` cutting out `H⁺ = maximalRealSubfield H`, at any finite place `v` of `F₀` with
`c` in the decomposition group `D_v`, a place `w₀` of `H` lying under `placeOver v` is unramified
over `H⁺` (`ramificationIdx (𝓞 H⁺) = 1`) iff `c` is NOT in the inertia group `I_v`. -/
lemma ramificationIdx_maxReal_eq_one_iff_notMem_inertia
    {F₀ H : Type} [Field F₀] [New.EmbeddedNumberField F₀] [Field H] [New.EmbeddedNumberField H]
    [IsCMField H] [Algebra F₀ H] [IsScalarTower F₀ H New.Ω] [IsGalois F₀ H]
    [Algebra F₀ (maximalRealSubfield H)] [IsScalarTower F₀ (maximalRealSubfield H) H]
    [IsScalarTower F₀ (maximalRealSubfield H) New.Ω] [IsGalois F₀ (maximalRealSubfield H)]
    (U : OpenSubgroup Gal(New.Ω / F₀)) [U.toSubgroup.Normal] [New.IsProGalois U.toSubgroup H New.Ω]
    [IsMulCommutative (Gal(New.Ω / F₀) ⧸ U.toSubgroup)]
    {c : Gal(New.Ω / F₀) ⧸ U.toSubgroup} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (U_plus : OpenSubgroup Gal(New.Ω / F₀)) [U_plus.toSubgroup.Normal]
    [New.IsProGalois U_plus.toSubgroup (maximalRealSubfield H) New.Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    {v : New.FinPlace F₀} {w₀ : New.FinPlace H} (hw₀ : New.IsPlaceOver (New.placeOver v) w₀)
    (hcD : c ∈ (New.decompGroup Gal(New.Ω / F₀) (New.placeOver v)).map (QuotientGroup.mk' U.toSubgroup)) :
    w₀.asIdeal.ramificationIdx (𝓞 (maximalRealSubfield H)) = 1 ↔
      c ∉ (New.inertiaGroup Gal(New.Ω / F₀) (New.placeOver v)).map (QuotientGroup.mk' U.toSubgroup) := by
  let F := maximalRealSubfield H
  let A := New.placeOver v
  let w₀p : New.FinPlace F := w₀.below F
  have hw₀p : New.IsPlaceOver A w₀p := fun x ↦ by
    change A.valuation (algebraMap F New.Ω (x : F)) < 1 ↔ algebraMap (𝓞 F) (𝓞 H) x ∈ w₀.asIdeal
    rw [IsScalarTower.algebraMap_apply F H New.Ω]
    exact hw₀ (algebraMap (𝓞 F) (𝓞 H) x)
  have hU_le_Up : U.toSubgroup ≤ U_plus.toSubgroup := fun g hg ↦ by
    rw [hU_plus, Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).2 hg]
    exact Subgroup.one_mem _
  have hU_eq_fix := (New.eq_fixingSubgroup_of_isProGalois (Γ := Gal(New.Ω / F₀)) (K := F₀) (L := H)
    (V := U.toSubgroup)).1
  have hUp_eq_fix := (New.eq_fixingSubgroup_of_isProGalois (Γ := Gal(New.Ω / F₀)) (K := F₀) (L := F)
    (V := U_plus.toSubgroup)).1
  -- Embed `Gal(Ω / F)` into `Gal(Ω / F₀)` with image `U_plus`.
  let emb : Gal(New.Ω / F) →* Gal(New.Ω / F₀) :=
    { toFun := fun g ↦
        { g.toRingEquiv with
          commutes' := fun x ↦ by
            have := g.commutes (algebraMap F₀ F x)
            simp [IsScalarTower.algebraMap_apply F₀ F New.Ω, this] }
      map_one' := AlgEquiv.ext fun _ ↦ rfl
      map_mul' := fun _ _ ↦ AlgEquiv.ext fun _ ↦ rfl }
  have hemb_mem_Up (g : Gal(New.Ω / F)) : emb g ∈ U_plus.toSubgroup := by
    rw [hUp_eq_fix]
    rintro ⟨_, y, rfl⟩
    exact g.commutes y
  -- `U' = emb⁻¹(U)` is the open subgroup of `Gal(Ω / F)` cutting out `H`.
  let U' : Subgroup Gal(New.Ω / F) := U.toSubgroup.comap emb
  have hemb_cont : Continuous emb :=
    New.continuous_of_equivariant_emb (RingHom.id New.Ω) fun _ _ ↦ rfl
  have hU'_open : U'.IsOpen := U.isOpen'.preimage hemb_cont
  have _ : Fact U'.IsOpen := ⟨hU'_open⟩
  have _ : IsClosed (U' : Set Gal(New.Ω / F)) := U'.isClosed_of_isOpen hU'_open
  have hU'_pro : New.IsProGalois U' H New.Ω := by
    have hbase : New.IsProGalois U' (New.fixedFieldOf U') New.Ω := inferInstance
    have hgal : IsGaloisGroup U' H New.Ω :=
      { faithful := hbase.faithful
        commutes := ⟨fun σ x z ↦ by
          rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
          congr 1
          have hσU : emb σ.1 ∈ U.toSubgroup := σ.2
          rw [hU_eq_fix] at hσU
          exact hσU ⟨algebraMap H New.Ω x, x, rfl⟩⟩
        isInvariant := ⟨fun x hx ↦ by
          have hxU : ∀ u : U.toSubgroup, u • x = x := fun u ↦ by
            have hu_fixF : ∀ y : F, (u.1 : Gal(New.Ω / F₀)) (algebraMap F New.Ω y) =
                algebraMap F New.Ω y := fun y ↦ by
              have hu_Up : u.1 ∈ U_plus.toSubgroup := hU_le_Up u.2
              rw [hUp_eq_fix] at hu_Up
              exact hu_Up ⟨algebraMap F New.Ω y, y, rfl⟩
            let g' : Gal(New.Ω / F) := { u.1.toRingEquiv with commutes' := hu_fixF }
            have hg'_mem : g' ∈ U' := by
              change emb g' ∈ U.toSubgroup
              have : emb g' = u.1 := AlgEquiv.ext fun _ ↦ rfl
              rw [this]; exact u.2
            exact hx ⟨g', hg'_mem⟩
          exact (inferInstance : New.IsProGalois U.toSubgroup H New.Ω).isInvariant.isInvariant x hxU⟩ }
    exact { toIsGaloisGroup := hgal
            isOpen_stabilizer := fun x ↦ hbase.isOpen_stabilizer x }
  -- Since `c ∈ D_v`, `w₀` is fixed by `star`, so `e(w₀/F) * f(w₀/F) = 2`.
  have hstar_fix : star w₀ = w₀ := by
    obtain ⟨γ, hγD, hγc⟩ := hcD
    have hγ_Up : γ ∈ U_plus.toSubgroup := by
      rw [hU_plus, Subgroup.mem_comap, QuotientGroup.mk'_apply]
      exact hγc.symm ▸ Subgroup.mem_zpowers c
    have hγ_fixF : ∀ y : F, γ (algebraMap F New.Ω y) = algebraMap F New.Ω y := fun y ↦ by
      rw [hUp_eq_fix] at hγ_Up
      exact hγ_Up ⟨algebraMap F New.Ω y, y, rfl⟩
    have hγ_notU : γ ∉ U.toSubgroup := fun hU ↦ hc1 (hγc.symm.trans ((QuotientGroup.eq_one_iff γ).2 hU))
    have hγ_res_ne : ∃ y : H, γ (algebraMap H New.Ω y) ≠ algebraMap H New.Ω y := by
      by_contra h
      push Not at h
      apply hγ_notU
      rw [hU_eq_fix]
      rintro ⟨_, y, rfl⟩
      exact h y
    let γF : Gal(New.Ω / F) := { γ.toRingEquiv with commutes' := hγ_fixF }
    have hτ_eq : γF.restrictNormal H = IsCMField.complexConj H := by
      induction hτg : γF.restrictNormal H using New.Cohomology.gal_maximalReal_induction with
      | h_one =>
        exfalso
        obtain ⟨y, hy⟩ := hγ_res_ne
        have hcomm := γF.restrictNormal_commutes H y
        rw [hτg, AlgEquiv.one_apply] at hcomm
        exact hy hcomm.symm
      | h_conj => rfl
    have hγ_star (y : H) : γ (algebraMap H New.Ω y) = algebraMap H New.Ω (star y) := by
      have hcomm := γF.restrictNormal_commutes H y
      rw [hτ_eq] at hcomm
      exact hcomm.symm
    apply HeightOneSpectrum.ext
    ext y
    rw [New.mem_star_place, ← hw₀ (star y), ← hw₀ y, New.coe_star_ringOfIntegers, ← hγ_star (y : H)]
    have hγA : γ • A = A := MulAction.mem_stabilizer_iff.1 hγD
    have hval := New.smul_apply_smul_lt_one_iff (A := A) γ (x := algebraMap H New.Ω (y : H))
    rw [hγA] at hval
    exact hval
  have hcard_fiber : {u : New.FinPlace H | u.below F = w₀p}.ncard = 1 := by
    have hset : {u : New.FinPlace H | u.below F = w₀p} = {w₀} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hu
        obtain ⟨σ, hσ⟩ := New.FinPlace.exists_gal_comap_eq (K := F) (L := H) hu.symm
        induction σ using New.Cohomology.gal_maximalReal_induction with
        | h_one =>
          rw [← hσ]
          exact HeightOneSpectrum.ext (by ext x; rfl)
        | h_conj =>
          rw [← hσ]
          have hcomap_star : w₀.comap (IsCMField.complexConj H : H →+* H) = star w₀ := by
            apply HeightOneSpectrum.ext
            ext x
            change RingOfIntegers.mapRingHom (IsCMField.complexConj H : H →+* H) x ∈ w₀.asIdeal ↔ _
            rw [New.mem_star_place]
            have hx : RingOfIntegers.mapRingHom (IsCMField.complexConj H : H →+* H) x = star x := by
              apply NumberField.RingOfIntegers.coe_injective
              exact (New.coe_star_ringOfIntegers x).symm
            rw [hx]
          rw [hcomap_star, hstar_fix]
      · rintro rfl; rfl
    rw [hset, Set.ncard_singleton]
  have hef : w₀.asIdeal.ramificationIdx (𝓞 F) * w₀.asIdeal.inertiaDeg (𝓞 F) = 2 := by
    have h := w₀.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F)
    rw [hcard_fiber, one_mul, Algebra.IsQuadraticExtension.finrank_eq_two] at h
    exact h
  constructor
  · intro he1 hcI
    obtain ⟨τ, hτI, hτc⟩ := hcI
    change QuotientGroup.mk (s := U.toSubgroup) τ = c at hτc
    have he1' : w₀.asIdeal.ramificationIdx (𝓞 F) = 1 := he1
    have hf2 : w₀.asIdeal.inertiaDeg (𝓞 F) = 2 := by rw [he1', one_mul] at hef; exact hef
    obtain ⟨φ, hφ⟩ := hw₀p.exists_isFrob Gal(New.Ω / F)
    have hφ_in_zpow : QuotientGroup.mk (s := U.toSubgroup) (emb φ) ∈ Subgroup.zpowers c := by
      have hmem := hemb_mem_Up φ
      rw [hU_plus, Subgroup.mem_comap, QuotientGroup.mk'_apply] at hmem
      exact hmem
    have hφ_cases : QuotientGroup.mk (s := U.toSubgroup) (emb φ) = 1 ∨
        QuotientGroup.mk (s := U.toSubgroup) (emb φ) = c := by
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hφ_in_zpow
      rw [← hn]
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · left; rw [← two_mul, zpow_mul, zpow_two, hc2, one_zpow]
      · right; rw [zpow_add, zpow_mul, zpow_two, hc2, one_zpow, one_mul, zpow_one]
    have hroot : ∀ x : 𝓞 H, x ^ w₀p.q - x ∈ w₀.asIdeal := by
      have hex_ψ : ∃ ψ : Gal(New.Ω / F₀), ψ ∈ U.toSubgroup ∧ New.IsFrob A w₀p.q ψ := by
        rcases hφ_cases with h1 | hc'
        · exact ⟨emb φ, (QuotientGroup.eq_one_iff _).1 h1, hφ⟩
        · refine ⟨τ⁻¹ * emb φ, ?_, ?_⟩
          · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hτc, hc',
              inv_mul_cancel]
          · have hτ_inv : New.IsFrob A 1 τ⁻¹ := (New.inertiaGroup Gal(New.Ω / F₀) A).inv_mem hτI
            have hmul := (hτ_inv.mul_iff (q' := w₀p.q) (τ := emb φ)).2 hφ
            simpa using hmul
      obtain ⟨ψ, hψU, hψFrob⟩ := hex_ψ
      intro x
      rw [← hw₀ (x ^ w₀p.q - x)]
      have hx_le : A.valuation (algebraMap H New.Ω (x : H)) ≤ 1 :=
        (A.valuation_le_one_iff _).2 (New.Cohomology.algebraMap_ringOfIntegers_mem A x)
      have hψ_fix : ψ • algebraMap H New.Ω (x : H) = algebraMap H New.Ω (x : H) := by
        rw [hU_eq_fix] at hψU
        exact hψU ⟨algebraMap H New.Ω (x : H), (x : H), rfl⟩
      have hlt := hψFrob.valuation_sub_pow_lt_one hx_le
      rw [hψ_fix] at hlt
      have heq : algebraMap H New.Ω ((x ^ w₀p.q - x : 𝓞 H) : H) =
          -(algebraMap H New.Ω (x : H) - (algebraMap H New.Ω (x : H)) ^ w₀p.q) := by
        push_cast; ring
      rw [heq, Valuation.map_neg]
      exact hlt
    have _ : w₀.asIdeal.IsMaximal := w₀.isPrime.isMaximal w₀.ne_bot
    let _ : Field (𝓞 H ⧸ w₀.asIdeal) := Ideal.Quotient.field w₀.asIdeal
    let P : Polynomial (𝓞 H ⧸ w₀.asIdeal) := Polynomial.X ^ w₀p.q - Polynomial.X
    have hP_ne : P ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
        (by rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact w₀p.one_lt_q),
        Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at hdeg
      have := w₀p.one_lt_q
      omega
    have hcard_le : Fintype.card (𝓞 H ⧸ w₀.asIdeal) ≤ w₀p.q := by
      have hsub : (Finset.univ : Finset (𝓞 H ⧸ w₀.asIdeal)) ⊆ P.roots.toFinset := by
        intro y _
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
        simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
        rw [← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact hroot x
      calc Fintype.card (𝓞 H ⧸ w₀.asIdeal)
          = (Finset.univ : Finset (𝓞 H ⧸ w₀.asIdeal)).card := rfl
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ w₀p.q := by
          dsimp only [P]
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
            (by rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact w₀p.one_lt_q),
            Polynomial.natDegree_X_pow]
    have hq_card : Fintype.card (𝓞 H ⧸ w₀.asIdeal) = w₀p.q ^ 2 := by
      have h1 : w₀.q = w₀p.q ^ 2 := by rw [q_eq_pow_inertiaDeg_below (F := F) w₀, hf2]
      rw [← h1, ← Nat.card_eq_fintype_card]
      exact (Ideal.absNorm_apply w₀.asIdeal).symm
    rw [hq_card] at hcard_le
    have hgt : w₀p.q < w₀p.q ^ 2 := by
      have hq1 := w₀p.one_lt_q
      nlinarith
    omega
  · intro hc_notI
    have hI_le_U' : New.inertiaGroup Gal(New.Ω / F) A ≤ U' := by
      intro g hg
      have hg_in_I : emb g ∈ New.inertiaGroup Gal(New.Ω / F₀) A := hg
      have hg_Up : emb g ∈ U_plus.toSubgroup := hemb_mem_Up g
      rw [hU_plus, Subgroup.mem_comap, QuotientGroup.mk'_apply] at hg_Up
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hg_Up
      change emb g ∈ U.toSubgroup
      rw [← QuotientGroup.eq_one_iff]
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← hn, ← two_mul, zpow_mul, zpow_two, hc2, one_zpow]
      · exfalso
        have hmk : QuotientGroup.mk (s := U.toSubgroup) (emb g) = c := by
          rw [← hn, zpow_add, zpow_mul, zpow_two, hc2, one_zpow, one_mul, zpow_one]
        exact hc_notI ⟨emb g, hg_in_I, hmk⟩
    exact hw₀p.ramificationIdx_eq_one_of_inertiaGroup_le U' hw₀ hI_le_U'

/-- **General ramified-or-unramified inert (`c ∈ D_v`) Euler-factor depletion at `z = 1`:**
for ANY abelian CM extension `H / F₀` (`U`, `c`, `U_plus`, with `F₀` totally real) and ANY finite
place `v` of `F₀` (ramified OR unramified in `H / F₀`!) with `c ∈ D_v`,
`∏_{ψ odd} (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal) = (2 : ℂ) ^ #{w | v, e(w / H⁺) = 1}`.
Extends `New.prod_odd_depletion_eq_two_pow_of_unramified_inert` to cover ramified dyadic primes! -/
theorem prod_odd_depletion_eq_two_pow_of_mem_decomp
    {F₀ H : Type} [Field F₀] [New.EmbeddedNumberField F₀] [IsTotallyReal F₀]
    [Field H] [New.EmbeddedNumberField H] [IsCMField H]
    [Algebra F₀ H] [IsScalarTower F₀ H New.Ω] [IsGalois F₀ H]
    [Algebra F₀ (maximalRealSubfield H)] [IsScalarTower F₀ (maximalRealSubfield H) H]
    [IsScalarTower F₀ (maximalRealSubfield H) New.Ω] [IsGalois F₀ (maximalRealSubfield H)]
    (U : OpenSubgroup Gal(New.Ω / F₀)) [U.toSubgroup.Normal] [New.IsProGalois U.toSubgroup H New.Ω]
    [IsMulCommutative (Gal(New.Ω / F₀) ⧸ U.toSubgroup)]
    {c : Gal(New.Ω / F₀) ⧸ U.toSubgroup} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (U_plus : OpenSubgroup Gal(New.Ω / F₀)) [U_plus.toSubgroup.Normal]
    [New.IsProGalois U_plus.toSubgroup (maximalRealSubfield H) New.Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    {v : New.FinPlace F₀}
    (hcD : c ∈ (New.decompGroup Gal(New.Ω / F₀) (New.placeOver v)).map (QuotientGroup.mk' U.toSubgroup)) :
    let _ : Finite (Gal(New.Ω / F₀) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(New.Ω / F₀) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
    (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F₀) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
        (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) =
      (2 : ℂ) ^ {w : New.FinPlace H | w.below F₀ = v ∧
        w.asIdeal.ramificationIdx (𝓞 (maximalRealSubfield H)) = 1}.ncard := by
  intro hFinG hFintypeHom
  let G := Gal(New.Ω / F₀) ⧸ U.toSubgroup
  let : CommGroup G := { (inferInstance : Group G) with mul_comm := IsMulCommutative.is_comm.comm }
  let : Fintype G := Fintype.ofFinite G
  let A := New.placeOver v
  let I_v : Subgroup G := (New.inertiaGroup Gal(New.Ω / F₀) A).map (QuotientGroup.mk' U.toSubgroup)
  let D_v : Subgroup G := (New.decompGroup Gal(New.Ω / F₀) A).map (QuotientGroup.mk' U.toSubgroup)
  obtain ⟨w₀, hw₀, hw₀_below⟩ := v.isPlaceOver_placeOver.exists_above (L := H)
  have hU_eq_fix := (New.eq_fixingSubgroup_of_isProGalois (Γ := Gal(New.Ω / F₀)) (K := F₀) (L := H)
    (V := U.toSubgroup)).1
  have hUp_eq_fix := (New.eq_fixingSubgroup_of_isProGalois (Γ := Gal(New.Ω / F₀)) (K := F₀)
    (L := maximalRealSubfield H) (V := U_plus.toSubgroup)).1
  -- All places `w` of `H` over `v` have the same `ramificationIdx (𝓞 H⁺)` (since `H / F₀` is Galois).
  have hstar_w₀ : star w₀ = w₀ := by
    obtain ⟨γ, hγD, hγc⟩ := hcD
    have hγ_Up : γ ∈ U_plus.toSubgroup := by
      rw [hU_plus, Subgroup.mem_comap, QuotientGroup.mk'_apply]
      exact hγc.symm ▸ Subgroup.mem_zpowers c
    have hγ_fixF : ∀ y : maximalRealSubfield H, γ (algebraMap (maximalRealSubfield H) New.Ω y) =
        algebraMap (maximalRealSubfield H) New.Ω y := fun y ↦ by
      rw [hUp_eq_fix] at hγ_Up
      exact hγ_Up ⟨algebraMap (maximalRealSubfield H) New.Ω y, y, rfl⟩
    have hγ_notU : γ ∉ U.toSubgroup := fun hU ↦ hc1 (hγc.symm.trans ((QuotientGroup.eq_one_iff γ).2 hU))
    let γF : Gal(New.Ω / maximalRealSubfield H) := { γ.toRingEquiv with commutes' := hγ_fixF }
    have hτ_eq : γF.restrictNormal H = IsCMField.complexConj H := by
      induction hτg : γF.restrictNormal H using New.Cohomology.gal_maximalReal_induction with
      | h_one =>
        exfalso
        apply hγ_notU
        rw [hU_eq_fix]
        rintro ⟨_, y, rfl⟩
        have hcomm := γF.restrictNormal_commutes H y
        rw [hτg, AlgEquiv.one_apply] at hcomm
        exact hcomm.symm
      | h_conj => rfl
    apply HeightOneSpectrum.ext
    ext y
    rw [New.mem_star_place, ← hw₀ (star y), ← hw₀ y, New.coe_star_ringOfIntegers]
    have hγ_star : γ (algebraMap H New.Ω (y : H)) = algebraMap H New.Ω (star (y : H)) := by
      have hcomm := γF.restrictNormal_commutes H (y : H)
      rw [hτ_eq] at hcomm
      exact hcomm.symm
    rw [← hγ_star]
    have hγA : γ • A = A := MulAction.mem_stabilizer_iff.1 hγD
    have hval := New.smul_apply_smul_lt_one_iff (A := A) γ (x := algebraMap H New.Ω (y : H))
    rw [hγA] at hval
    exact hval
  have hram_const (w : New.FinPlace H) (hw : w.below F₀ = v) :
      w.asIdeal.ramificationIdx (𝓞 (maximalRealSubfield H)) =
        w₀.asIdeal.ramificationIdx (𝓞 (maximalRealSubfield H)) := by
    obtain ⟨σ, hσ⟩ := New.FinPlace.exists_gal_comap_eq (K := F₀) (L := H) (hw₀_below.trans hw.symm)
    have hσ_real (x : maximalRealSubfield H) : σ (x : H) ∈ maximalRealSubfield H := by
      rw [New.mem_maximalRealSubfield_iff_star_eq]
      have hcomm := New.OddPart.RitterWeiss.Tate.cmConjugation_commutes (F := F₀) σ
      have h1 : star (σ (x : H)) = σ (star (x : H)) := AlgEquiv.congr_fun hcomm.eq (x : H)
      have hx : star (x : H) = (x : H) := New.mem_maximalRealSubfield_iff_star_eq.1 x.2
      rw [hx] at h1
      exact h1
    let σF : maximalRealSubfield H ≃ₐ[F₀] maximalRealSubfield H :=
      AlgEquiv.ofBijective
        ({ toFun := fun x ↦ ⟨σ (x : H), hσ_real x⟩
           map_one' := Subtype.ext (map_one σ)
           map_mul' := fun a b ↦ Subtype.ext (map_mul σ a.1 b.1)
           map_zero' := Subtype.ext (map_zero σ)
           map_add' := fun a b ↦ Subtype.ext (map_add σ a.1 b.1)
           commutes' := fun r ↦ Subtype.ext (by
             change σ (algebraMap (maximalRealSubfield H) H (algebraMap F₀ (maximalRealSubfield H) r)) =
               algebraMap (maximalRealSubfield H) H (algebraMap F₀ (maximalRealSubfield H) r)
             rw [← IsScalarTower.algebraMap_apply F₀ (maximalRealSubfield H) H]
             exact σ.commutes r) } :
          maximalRealSubfield H →ₐ[F₀] maximalRealSubfield H)
        ⟨fun a b hab ↦ Subtype.ext (σ.injective (congrArg Subtype.val hab)),
          fun y ↦ ⟨⟨σ.symm y.1, by
            rw [New.mem_maximalRealSubfield_iff_star_eq]
            have hcomm := New.OddPart.RitterWeiss.Tate.cmConjugation_commutes (F := F₀) σ.symm
            have h1 : star (σ.symm y.1) = σ.symm (star y.1) := AlgEquiv.congr_fun hcomm.eq y.1
            have hy : star y.1 = y.1 := New.mem_maximalRealSubfield_iff_star_eq.1 y.2
            rw [hy] at h1
            exact h1⟩, Subtype.ext (σ.apply_symm_apply y.1)⟩⟩
    have hw_q : w.q = w₀.q := by
      rw [← hσ]
      exact q_comap_ringEquiv w₀ σ.toRingEquiv
    have hwp_q : (w.below (maximalRealSubfield H)).q = (w₀.below (maximalRealSubfield H)).q := by
      have hbelow : (w.below (maximalRealSubfield H)) =
          (w₀.below (maximalRealSubfield H)).comap σF.toRingHom := by
        apply HeightOneSpectrum.ext
        ext x
        rw [← hσ]
        rfl
      rw [hbelow]
      exact q_comap_ringEquiv (w₀.below (maximalRealSubfield H)) σF.toRingEquiv
    have hf_eq : w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) =
        w₀.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) := by
      have h1 := q_eq_pow_inertiaDeg_below (F := maximalRealSubfield H) w
      have h2 := q_eq_pow_inertiaDeg_below (F := maximalRealSubfield H) w₀
      rw [hw_q, hwp_q] at h1
      exact Nat.pow_right_injective (w₀.below (maximalRealSubfield H)).one_lt_q (h1.symm.trans h2)
    have hcard_u (u : New.FinPlace H) (hu : u.below F₀ = v) :
        u.asIdeal.ramificationIdx (𝓞 (maximalRealSubfield H)) *
          u.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) = 2 := by
      obtain ⟨τ, hτ⟩ := New.FinPlace.exists_gal_comap_eq (K := F₀) (L := H) (hw₀_below.trans hu.symm)
      have hsmul (z : New.FinPlace H) : New.OddPart.RitterWeiss.Tate.cmConjugation F₀ H • z = star z := by
        have h1 := GroundTheory.Global.AdeleBaseChange.comapPrime_eq_inv_smul
          (New.OddPart.RitterWeiss.Tate.cmConjugation F₀ H) z
        have hinv : (New.OddPart.RitterWeiss.Tate.cmConjugation F₀ H)⁻¹ =
            New.OddPart.RitterWeiss.Tate.cmConjugation F₀ H :=
          inv_eq_of_mul_eq_one_left New.OddPart.RitterWeiss.Tate.cmConjugation_sq
        rw [hinv] at h1
        exact h1.symm
      have hstar_u : New.OddPart.RitterWeiss.Tate.cmConjugation F₀ H • u = u := by
        rw [hsmul, ← hτ]
        have hcomm := New.OddPart.RitterWeiss.Tate.cmConjugation_commutes (F := F₀) τ
        have h2 : w₀.comap (τ : H →+* H) = τ⁻¹ • w₀ :=
          GroundTheory.Global.AdeleBaseChange.comapPrime_eq_inv_smul τ w₀
        rw [h2, ← hsmul, ← mul_smul, hcomm.inv_right.eq, mul_smul, hsmul, hstar_w₀]
      have h := u.ncard_mul_ramificationIdx_mul_inertiaDeg (K := maximalRealSubfield H)
      rw [CMRay.fixed_place_fibre hstar_u, Set.ncard_singleton, one_mul,
        Algebra.IsQuadraticExtension.finrank_eq_two] at h
      exact h
    have he₁ := hcard_u w hw
    have he₂ := hcard_u w₀ hw₀_below
    rw [hf_eq] at he₁
    exact mul_right_cancel₀ (w₀.asIdeal.inertiaDeg_pos (𝓞 (maximalRealSubfield H))).ne'
      (he₁.trans he₂.symm)
  by_cases hcI : c ∈ I_v
  · have hprod_one :
        (∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) = 1 := by
      refine Finset.prod_eq_one fun ψ hψ ↦ ?_
      have hram : ¬ New.inertiaGroup Gal(New.Ω / F₀) A ≤ New.QZChar.ker (New.pullbackQZChar U ψ) := by
        intro hle
        obtain ⟨τ, hτI, hτc⟩ := hcI
        change QuotientGroup.mk (s := U.toSubgroup) τ = c at hτc
        have h0 := hle hτI
        rw [New.QZChar.mem_ker_iff, ← ofAdd_eq_one, ← New.QZChar.toHom_apply,
          New.pullbackQZChar_apply, hτc] at h0
        exact (Finset.mem_filter.1 hψ).2 h0
      rw [New.QZChar.artinHeckeChar_prime_of_ramified _ hram, sub_zero]
    have hne1 : w₀.asIdeal.ramificationIdx (𝓞 (maximalRealSubfield H)) ≠ 1 :=
      fun h1 ↦ ((ramificationIdx_maxReal_eq_one_iff_notMem_inertia U hc2 hc1 U_plus hU_plus hw₀ hcD).1 h1) hcI
    have hempty : {w : New.FinPlace H | w.below F₀ = v ∧
        w.asIdeal.ramificationIdx (𝓞 (maximalRealSubfield H)) = 1} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hw h1
      exact hne1 ((hram_const w hw).symm.trans h1)
    rw [hprod_one, hempty, Set.ncard_empty, pow_zero]
  · have he1_w₀ : w₀.asIdeal.ramificationIdx (𝓞 (maximalRealSubfield H)) = 1 :=
      (ramificationIdx_maxReal_eq_one_iff_notMem_inertia U hc2 hc1 U_plus hU_plus hw₀ hcD).2 hcI
    have hset_eq : {w : New.FinPlace H | w.below F₀ = v ∧
        w.asIdeal.ramificationIdx (𝓞 (maximalRealSubfield H)) = 1} =
        {w : New.FinPlace H | w.below F₀ = v} := by
      ext w
      simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hw
      rw [hram_const w hw, he1_w₀]
    rw [hset_eq]
    have hunr_iff (ψ : G →* Multiplicative New.QZ) :
        New.inertiaGroup Gal(New.Ω / F₀) A ≤ New.QZChar.ker (New.pullbackQZChar U ψ) ↔ I_v ≤ ψ.ker := by
      constructor
      · rintro hle _ ⟨g, hgI, rfl⟩
        rw [MonoidHom.mem_ker]
        have h0 := hle hgI
        rw [New.QZChar.mem_ker_iff, ← ofAdd_eq_one, ← New.QZChar.toHom_apply,
          New.pullbackQZChar_apply] at h0
        exact h0
      · intro hle g hgI
        rw [New.QZChar.mem_ker_iff, ← ofAdd_eq_one, ← New.QZChar.toHom_apply,
          New.pullbackQZChar_apply]
        exact hle ⟨g, hgI, rfl⟩
    let φ : Gal(New.Ω / F₀) := (v.isPlaceOver_placeOver.exists_isFrob Gal(New.Ω / F₀)).choose
    have hφ : New.IsFrob A v.q φ := (v.isPlaceOver_placeOver.exists_isFrob Gal(New.Ω / F₀)).choose_spec
    let φ_G : G := QuotientGroup.mk φ
    have hsplit : (∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) =
        ∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative New.QZ ↦ ψ c ≠ 1 ∧ I_v ≤ ψ.ker),
          (1 - (New.qzToComplex (ψ φ_G) : ℂ)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not
        (Finset.univ.filter fun ψ : G →* Multiplicative New.QZ ↦ ψ c ≠ 1) (fun ψ ↦ I_v ≤ ψ.ker)]
      have h1 : (∏ ψ ∈ (Finset.univ.filter fun ψ : G →* Multiplicative New.QZ ↦ ψ c ≠ 1).filter
            (fun ψ ↦ ¬ I_v ≤ ψ.ker),
            (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) = 1 := by
        refine Finset.prod_eq_one fun ψ hψ ↦ ?_
        have hram : ¬ New.inertiaGroup Gal(New.Ω / F₀) A ≤ New.QZChar.ker (New.pullbackQZChar U ψ) :=
          mt (hunr_iff ψ).1 (Finset.mem_filter.1 hψ).2
        rw [New.QZChar.artinHeckeChar_prime_of_ramified _ hram, sub_zero]
      rw [h1, mul_one]
      have hfilt : (Finset.univ.filter fun ψ : G →* Multiplicative New.QZ ↦ ψ c ≠ 1).filter
          (fun ψ ↦ I_v ≤ ψ.ker) =
          Finset.univ.filter fun ψ : G →* Multiplicative New.QZ ↦ ψ c ≠ 1 ∧ I_v ≤ ψ.ker := by
        ext ψ; simp
      rw [hfilt]
      refine Finset.prod_congr rfl fun ψ hψ ↦ ?_
      have hunr := (hunr_iff ψ).2 (Finset.mem_filter.1 hψ).2.2
      rw [New.QZChar.artinHeckeChar_prime_of_unramified _ hunr hφ, New.pullbackQZChar_apply]
    rw [hsplit]
    let Q := G ⧸ I_v
    let _ : Fintype Q := Fintype.ofFinite Q
    let _ : Fintype (Q →* Multiplicative New.QZ) := Fintype.ofFinite _
    let cQ : Q := QuotientGroup.mk c
    let φQ : Q := QuotientGroup.mk φ_G
    have hcQ2 : cQ * cQ = 1 := by
      change QuotientGroup.mk (c * c) = 1
      rw [hc2, QuotientGroup.mk_one]
    have hcQ1 : cQ ≠ 1 := fun h ↦ hcI ((QuotientGroup.eq_one_iff c).1 h)
    have hD_map : D_v.map (QuotientGroup.mk' I_v) = Subgroup.zpowers φQ := by
      apply le_antisymm
      · rintro _ ⟨d, ⟨g, hgD, rfl⟩, rfl⟩
        let V : Subgroup Gal(New.Ω / F₀) :=
          (U.toSubgroup ⊔ New.inertiaGroup Gal(New.Ω / F₀) A) ⊔ Subgroup.zpowers φ
        have hV_open : V.IsOpen := Subgroup.isOpen_mono (le_sup_left.trans le_sup_left) U.isOpen'
        have hD_le_V : New.decompGroup Gal(New.Ω / F₀) A ≤ V :=
          v.isPlaceOver_placeOver.decompGroup_le hφ hV_open (le_sup_right.trans le_sup_left)
            ((le_sup_right : Subgroup.zpowers φ ≤ V) (Subgroup.mem_zpowers φ))
        have hgV : g ∈ V := hD_le_V hgD
        have hmap_V : V.map ((QuotientGroup.mk' I_v).comp (QuotientGroup.mk' U.toSubgroup)) =
            Subgroup.zpowers φQ := by
          rw [Subgroup.map_sup, Subgroup.map_sup]
          have h1 : U.toSubgroup.map ((QuotientGroup.mk' I_v).comp (QuotientGroup.mk' U.toSubgroup)) = ⊥ := by
            ext y; simp only [Subgroup.mem_map, Subgroup.mem_bot, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
            constructor
            · rintro ⟨u, hu, rfl⟩
              have hu1 : QuotientGroup.mk (s := U.toSubgroup) u = 1 := (QuotientGroup.eq_one_iff u).2 hu
              change QuotientGroup.mk (QuotientGroup.mk (s := U.toSubgroup) u) = 1
              rw [hu1, QuotientGroup.mk_one]
            · rintro rfl; exact ⟨1, U.toSubgroup.one_mem, by simp⟩
          have h2 : (New.inertiaGroup Gal(New.Ω / F₀) A).map
              ((QuotientGroup.mk' I_v).comp (QuotientGroup.mk' U.toSubgroup)) = ⊥ := by
            ext y; simp only [Subgroup.mem_map, Subgroup.mem_bot, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
            constructor
            · rintro ⟨u, hu, rfl⟩; exact (QuotientGroup.eq_one_iff _).2 ⟨u, hu, rfl⟩
            · rintro rfl; exact ⟨1, (New.inertiaGroup Gal(New.Ω / F₀) A).one_mem, by simp⟩
          have h3 : (Subgroup.zpowers φ).map
              ((QuotientGroup.mk' I_v).comp (QuotientGroup.mk' U.toSubgroup)) = Subgroup.zpowers φQ := by
            ext y; simp only [Subgroup.mem_map, Subgroup.mem_zpowers_iff, MonoidHom.comp_apply,
              QuotientGroup.mk'_apply]
            constructor
            · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
              exact ⟨n, by
                change φQ ^ n = QuotientGroup.mk (QuotientGroup.mk (s := U.toSubgroup) (φ ^ n))
                rw [QuotientGroup.mk_zpow, QuotientGroup.mk_zpow]⟩
            · rintro ⟨n, rfl⟩
              exact ⟨φ ^ n, ⟨n, rfl⟩, by
                change QuotientGroup.mk (QuotientGroup.mk (s := U.toSubgroup) (φ ^ n)) = φQ ^ n
                rw [QuotientGroup.mk_zpow, QuotientGroup.mk_zpow]⟩
          rw [h1, h2, h3, bot_sup_eq, bot_sup_eq]
        rw [← hmap_V]
        exact ⟨g, hgV, rfl⟩
      · exact Subgroup.zpowers_le.2 ⟨φ_G, ⟨φ, hφ.1, rfl⟩, rfl⟩
    have hcQ_mem : cQ ∈ Subgroup.zpowers φQ := hD_map ▸ ⟨c, hcD, rfl⟩
    have hbij : (∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Multiplicative New.QZ ↦ ψ c ≠ 1 ∧ I_v ≤ ψ.ker),
          (1 - (New.qzToComplex (ψ φ_G) : ℂ))) =
        ∏ ψq ∈ Finset.univ.filter (fun ψq : Q →* Multiplicative New.QZ ↦ ψq cQ ≠ 1),
          (1 - (New.qzToComplex (ψq φQ) : ℂ)) := by
      symm
      refine Finset.prod_bij (fun ψq _ ↦ ψq.comp (QuotientGroup.mk' I_v)) ?_ ?_ ?_ ?_
      · intro ψq hψq
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hψq).2, ?_⟩
        intro x hx
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          (QuotientGroup.eq_one_iff x).2 hx, map_one]
      · intro ψ₁ _ ψ₂ _ heq
        refine MonoidHom.ext fun q ↦ ?_
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        exact DFunLike.congr_fun heq g
      · intro ψ hψ
        obtain ⟨hcψ, hIψ⟩ := (Finset.mem_filter.1 hψ).2
        refine ⟨QuotientGroup.lift I_v ψ hIψ,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hcψ⟩, MonoidHom.ext fun g ↦ rfl⟩
      · intro ψq _
        rfl
    rw [hbij]
    have hprodQ := New.prod_odd_one_sub_qzToComplex_of_mem_zpowers hcQ2 hcQ1 hcQ_mem
    have hg_eq_plus :
        Fintype.card ((Q ⧸ Subgroup.zpowers cQ) ⧸
          Subgroup.zpowers (QuotientGroup.mk (s := Subgroup.zpowers cQ) φQ)) =
        Fintype.card (Q ⧸ Subgroup.zpowers φQ) := by
      let πC : Q →* (Q ⧸ Subgroup.zpowers cQ) ⧸
          Subgroup.zpowers (QuotientGroup.mk (s := Subgroup.zpowers cQ) φQ) :=
        (QuotientGroup.mk' _).comp (QuotientGroup.mk' (Subgroup.zpowers cQ))
      have hπC_surj : Function.Surjective πC :=
        (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
      have hπC_ker : πC.ker = Subgroup.zpowers φQ := by
        ext x
        simp only [MonoidHom.mem_ker, πC, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff, Subgroup.mem_zpowers_iff]
        constructor
        · rintro ⟨n, hn⟩
          have hdiff : (φQ ^ n)⁻¹ * x ∈ Subgroup.zpowers cQ := by
            rw [← QuotientGroup.eq (s := Subgroup.zpowers cQ), QuotientGroup.mk_zpow]
            exact hn
          have hmem : (φQ ^ n)⁻¹ * x ∈ Subgroup.zpowers φQ :=
            (Subgroup.zpowers_le.2 hcQ_mem) hdiff
          have hx_eq : x = φQ ^ n * ((φQ ^ n)⁻¹ * x) := by group
          rw [hx_eq]
          exact Subgroup.mem_zpowers_iff.1 ((Subgroup.zpowers φQ).mul_mem ⟨n, rfl⟩ hmem)
        · rintro ⟨n, rfl⟩
          exact ⟨n, (QuotientGroup.mk_zpow (N := Subgroup.zpowers cQ) φQ n).symm⟩
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact (Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hπC_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective πC hπC_surj)).toEquiv).symm
    rw [hprodQ, hg_eq_plus]
    congr 1
    have hcard_Q : Fintype.card (Q ⧸ Subgroup.zpowers φQ) = Nat.card (G ⧸ D_v) := by
      rw [← Nat.card_eq_fintype_card, ← hD_map]
      have hID : I_v ≤ D_v := Subgroup.map_mono fun g hg ↦ hg.1
      let πQD : G →* Q ⧸ D_v.map (QuotientGroup.mk' I_v) :=
        (QuotientGroup.mk' (D_v.map (QuotientGroup.mk' I_v))).comp (QuotientGroup.mk' I_v)
      have hπQD_surj : Function.Surjective πQD :=
        (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
      have hπQD_ker : πQD.ker = D_v := by
        ext g
        simp only [MonoidHom.mem_ker, πQD, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff, Subgroup.mem_map]
        constructor
        · rintro ⟨d, hd, hdg⟩
          have hdiff : d⁻¹ * g ∈ I_v := (QuotientGroup.eq (s := I_v)).1 hdg
          have hg_eq : g = d * (d⁻¹ * g) := by group
          rw [hg_eq]
          exact D_v.mul_mem hd (hID hdiff)
        · intro hg
          exact ⟨g, hg, rfl⟩
      let eQD : (G ⧸ D_v) ≃* (Q ⧸ D_v.map (QuotientGroup.mk' I_v)) :=
        (QuotientGroup.quotientMulEquivOfEq hπQD_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective πQD hπQD_surj)
      exact (Nat.card_congr eQD.toEquiv).symm
    rw [hcard_Q]
    have hcard_D : Nat.card D_v = w₀.asIdeal.ramificationIdx (𝓞 F₀) * w₀.asIdeal.inertiaDeg (𝓞 F₀) := by
      have h1 := v.isPlaceOver_placeOver.relIndex_decompGroup_eq U.toSubgroup hw₀
      have h2 : Nat.card D_v = U.toSubgroup.relIndex (New.decompGroup Gal(New.Ω / F₀) A) := by
        let resD : New.decompGroup Gal(New.Ω / F₀) A →* D_v :=
          ((QuotientGroup.mk' U.toSubgroup).comp (New.decompGroup Gal(New.Ω / F₀) A).subtype).codRestrict
            D_v (fun x ↦ ⟨x.1, x.2, rfl⟩)
        have hsurj : Function.Surjective resD := by
          rintro ⟨_, g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩
        have hker : resD.ker = U.toSubgroup.subgroupOf (New.decompGroup Gal(New.Ω / F₀) A) := by
          ext ⟨g, hg⟩
          simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff, resD,
            OneMemClass.coe_one]
          exact QuotientGroup.eq_one_iff g
        rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective resD hsurj).toEquiv,
          Nat.card_congr (QuotientGroup.quotientMulEquivOfEq hker).toEquiv]
        rfl
      rw [h2, h1]
    have hcard_G : Nat.card G = Module.finrank F₀ H := by
      change U.toSubgroup.index = Module.finrank F₀ H
      have hfin := New.index_range_eq_finrank_of_smul_eq_smul (Γ := Gal(New.Ω / F₀))
        (Γ' := U.toSubgroup) (K := F₀) (L := H) (φ := U.toSubgroup.subtype) (fun _ _ ↦ rfl)
      simpa [Subgroup.range_subtype] using hfin
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup D_v
    have hefg := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F₀) (L := H) (w := w₀)
    rw [hw₀_below] at hefg
    rw [hcard_G, hcard_D] at hlag
    have hef_pos : 0 < w₀.asIdeal.ramificationIdx (𝓞 F₀) * w₀.asIdeal.inertiaDeg (𝓞 F₀) :=
      mul_pos (w₀.asIdeal.ramificationIdx_pos (𝓞 F₀)) (w₀.asIdeal.inertiaDeg_pos (𝓞 F₀))
    exact Nat.eq_of_mul_eq_mul_right hef_pos (hlag.symm.trans hefg.symm)

/-- **Unconditional general abelian CM DKSW Lemma 2.12–2.13 cone-order identity (ZERO `hformula`,
ZERO `hreg`, ZERO unramifiedness hypothesis on `B_F`!):**
for EVERY abelian CM extension `H / F₀` (`U`, `c`, `U_plus`, `F₀` totally real), finite set
`B_F ⊆ FinPlace F₀` of primes with `c ∈ D_v` (ramified OR unramified in `H / F₀`!), finite set
`T_F ⊆ FinPlace F₀` of unramified smoothing primes disjoint from `B_F` with `smoothUnits H T_H`
torsion-free, and ANY compatible fundamental classes `(z, p, h)` defining the Ritter–Weiss
assembled cone `M` on `B_H = {w | w.below F₀ ∈ B_F}` (all of which are fixed by complex
conjugation):
`‖∏_{ψ odd} (∏_{v ∈ B_F} (1 - χ_ψ(v))) * (∏_{v ∈ T_F} (1 - χ_ψ(v) * N v)) * L_{F₀}(0, ψ)‖ = Nat.card (M ⧸ normImage c M)`. -/
theorem norm_prod_odd_smoothed_depleted_L_zero_eq_card_cm_fixed_cone
    {F₀ H : Type} [Field F₀] [New.EmbeddedNumberField F₀] [IsTotallyReal F₀]
    [Field H] [New.EmbeddedNumberField H] [IsCMField H]
    [Algebra F₀ H] [IsScalarTower F₀ H New.Ω] [IsGalois F₀ H]
    [Algebra F₀ (maximalRealSubfield H)] [IsScalarTower F₀ (maximalRealSubfield H) H]
    [IsScalarTower F₀ (maximalRealSubfield H) New.Ω] [IsGalois F₀ (maximalRealSubfield H)]
    (U : OpenSubgroup Gal(New.Ω / F₀)) [U.toSubgroup.Normal] [New.IsProGalois U.toSubgroup H New.Ω]
    [IsMulCommutative (Gal(New.Ω / F₀) ⧸ U.toSubgroup)]
    {c : Gal(New.Ω / F₀) ⧸ U.toSubgroup} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (U_plus : OpenSubgroup Gal(New.Ω / F₀)) [U_plus.toSubgroup.Normal]
    [New.IsProGalois U_plus.toSubgroup (maximalRealSubfield H) New.Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    (B_F : Finset (New.FinPlace F₀))
    (hB_F_decomp : ∀ v ∈ B_F,
      c ∈ (New.decompGroup Gal(New.Ω / F₀) (New.placeOver v)).map (QuotientGroup.mk' U.toSubgroup))
    (B : Finset (New.FinPlace H))
    (hU_above : ∀ w : New.FinPlace H,
      w ∈ New.OddPart.RitterWeiss.Tate.cmFixedPlaces F₀ B ↔ w.below F₀ ∈ B_F)
    (hB_stable : ∀ (g : H ≃ₐ[F₀] H) w, w ∈ B → g • w ∈ B)
    (w₀ : InfinitePlace H)
    (T_F : Finset (New.FinPlace F₀))
    (hT_unr : ∀ v ∈ T_F, New.inertiaGroup Gal(New.Ω / F₀) (New.placeOver v) ≤ U.toSubgroup)
    (T : Set (New.FinPlace H)) (hT_fin : T.Finite)
    (hT_above : ∀ w : New.FinPlace H, w ∈ T ↔ w.below F₀ ∈ T_F)
    (hT_stable : ∀ (g : H ≃ₐ[F₀] H) w, w ∈ T → g • w ∈ T)
    (hdisj_BT : Disjoint (↑B : Set (New.FinPlace H)) T)
    (hsmooth : ∀ ζ : Hˣ, IsOfFinOrder ζ → ζ ∈ New.smoothUnits H T → ζ = 1)
    (z : New.Z2 (New.OddPart.RitterWeiss.Tate.galoisClassRep F₀ H))
    (p : ∀ j, New.Z2 (New.OddPart.RitterWeiss.Tate.orbitLocalRep (F := F₀)
      (New.OddPart.RitterWeiss.Tate.cmFixedPlaces F₀ B) (Finset.univ : Finset (InfinitePlace H))
      (Sum.inr ⟨w₀, Finset.mem_univ w₀⟩) j))
    (h : ∀ j, New.OddPart.RitterWeiss.Tate.CompatibleClasses (p j) z
      (New.OddPart.RitterWeiss.Tate.subgroupIncl
        (New.OddPart.RitterWeiss.Tate.orbitDecomposition (F := F₀)
          (New.OddPart.RitterWeiss.Tate.cmFixedPlaces F₀ B) (Finset.univ : Finset (InfinitePlace H))
          (Sum.inr ⟨w₀, Finset.mem_univ w₀⟩) j))
      (New.OddPart.RitterWeiss.Tate.orbitEmbedding (F := F₀)
        (New.OddPart.RitterWeiss.Tate.cmFixedPlaces F₀ B) (Finset.univ : Finset (InfinitePlace H))
        (Sum.inr ⟨w₀, Finset.mem_univ w₀⟩) j)) :
    let _ : Finite (Gal(New.Ω / F₀) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(New.Ω / F₀) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
    let U_fix := New.OddPart.RitterWeiss.Tate.cmFixedPlaces F₀ B
    let u := New.OddPart.RitterWeiss.Tate.cmFixedResidualCoefficient B hB_stable T hT_stable
    let M := New.OddPart.RitterWeiss.Tate.AssembledModule z
      (New.OddPart.RitterWeiss.Tate.orbitDecomposition (F := F₀) U_fix (Finset.univ : Finset (InfinitePlace H))
        (Sum.inr ⟨w₀, Finset.mem_univ w₀⟩)) p
      (New.OddPart.RitterWeiss.Tate.orbitEmbedding (F := F₀) U_fix (Finset.univ : Finset (InfinitePlace H))
        (Sum.inr ⟨w₀, Finset.mem_univ w₀⟩)) h u
    ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F₀) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
        ((∏ v ∈ B_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
         (∏ v ∈ T_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ =
      (Nat.card (M ⧸ New.OddPart.RitterWeiss.Tate.normImage
        (New.OddPart.RitterWeiss.Tate.cmConjugation F₀ H) M) : ℝ) := by
  intro hFinG hFintypeHom U_fix u M
  let F := maximalRealSubfield H
  let π := FinPlace.below F (L := H)
  -- Algebraic cone-order identity from Part 1.
  have halg := card_cm_fixed_cone_mul_eq B hB_stable w₀ T hT_fin hT_stable hdisj_BT hsmooth z p h
  -- Analytic smoothed product identity from `AbelianClassNumberMinus`.
  obtain ⟨w_T, wp_T, hbelow_T, hsmooth_L⟩ :=
    smoothed_prod_odd_artinHeckeL_zero_mul_eq U c U_plus hU_plus T_F hT_unr
  -- Analytic `B_F`-depletion product (covering ramified AND unramified places!).
  have hdepl_prod :
      (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F₀) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
        ∏ v ∈ B_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) =
      (2 : ℂ) ^ (U_fix.filter fun w ↦ w.asIdeal.ramificationIdx (𝓞 F) = 1).card := by
    rw [Finset.prod_comm]
    have hterm (v : New.FinPlace F₀) (hv : v ∈ B_F) :=
      prod_odd_depletion_eq_two_pow_of_mem_decomp U hc2 hc1 U_plus hU_plus (hB_F_decomp v hv)
    rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum]
    congr 1
    let U_inert := U_fix.filter fun w ↦ w.asIdeal.ramificationIdx (𝓞 F) = 1
    have hpart : U_inert.card = ∑ v ∈ B_F, (U_inert.filter fun w ↦ w.below F₀ = v).card := by
      rw [← Finset.card_biUnion (fun v₁ _ v₂ _ hne ↦
        Finset.disjoint_left.2 fun w hw₁ hw₂ ↦
          hne ((Finset.mem_filter.1 hw₁).2.symm.trans (Finset.mem_filter.1 hw₂).2))]
      congr 1
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hw
        refine ⟨w.below F₀, (hU_above w).1 (Finset.mem_filter.1 hw).1, hw, rfl⟩
      · rintro ⟨_, _, hw, _⟩; exact hw
    rw [hpart]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hcoe : (↑(U_inert.filter fun w ↦ w.below F₀ = v) : Set (New.FinPlace H)) =
        {w : New.FinPlace H | w.below F₀ = v ∧ w.asIdeal.ramificationIdx (𝓞 F) = 1} := by
      ext w
      simp only [U_inert, Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨_, he⟩, hb⟩ ↦ ⟨hb, he⟩, fun ⟨hb, he⟩ ↦ ⟨⟨(hU_above w).2 (hb ▸ hv), he⟩, hb⟩⟩
    rw [← Set.ncard_coe_finset, hcoe]
  -- Match `‖∏ v ∈ T_F, (1 - v.q ^ f_H(v)) ^ g_H(v)‖ = ∏ w ∈ T, (w.q - 1)` (and similarly for `H⁺`).
  have hnorm_T_H :
      ‖∏ v ∈ T_F, (1 - (v.q : ℂ) ^ (w_T v).asIdeal.inertiaDeg (𝓞 F₀)) ^
          {u : New.FinPlace H | u.below F₀ = v}.ncard‖ =
      ((∏ w ∈ hT_fin.toFinset, (w.q - 1) : ℕ) : ℝ) := by
    rw [Complex.norm_prod]
    have hpart : ∏ w ∈ hT_fin.toFinset, (w.q - 1) =
        ∏ v ∈ T_F, ∏ w ∈ hT_fin.toFinset.filter (fun w ↦ w.below F₀ = v), (w.q - 1) := by
      rw [← Finset.prod_biUnion (fun v₁ _ v₂ _ hne ↦
        Finset.disjoint_left.2 fun w hw₁ hw₂ ↦
          hne ((Finset.mem_filter.1 hw₁).2.symm.trans (Finset.mem_filter.1 hw₂).2))]
      congr 1
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨fun hw ↦ ⟨w.below F₀, (hT_above w).1 hw, hw, rfl⟩, fun ⟨_, _, hw, _⟩ ↦ hw⟩
    rw [hpart, Nat.cast_prod]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hqw_const (w : New.FinPlace H) (hw : w.below F₀ = v) :
        w.q = v.q ^ (w_T v).asIdeal.inertiaDeg (𝓞 F₀) := by
      obtain ⟨σ, hσ⟩ := New.FinPlace.exists_gal_comap_eq (K := F₀) (L := H) ((hbelow_T v hv).1.trans hw.symm)
      have h1 : w.q = (w_T v).q := by rw [← hσ]; exact q_comap_ringEquiv (w_T v) σ.toRingEquiv
      rw [h1, q_eq_pow_inertiaDeg_below (F := F₀) (w_T v), (hbelow_T v hv).1]
    have hcard_eq : (hT_fin.toFinset.filter (fun w ↦ w.below F₀ = v)).card =
        {u : New.FinPlace H | u.below F₀ = v}.ncard := by
      have hcoe : (↑(hT_fin.toFinset.filter fun w ↦ w.below F₀ = v) : Set (New.FinPlace H)) =
          {u : New.FinPlace H | u.below F₀ = v} := by
        ext w; simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hT_above w).2 (h ▸ hv), h⟩⟩
      rw [← Set.ncard_coe_finset, hcoe]
    have hq_ge : 1 ≤ v.q ^ (w_T v).asIdeal.inertiaDeg (𝓞 F₀) :=
      Nat.one_le_pow _ _ (Nat.pos_of_ne_zero v.q_ne_zero)
    have hprod_fib : ∏ w ∈ hT_fin.toFinset.filter (fun w ↦ w.below F₀ = v), (w.q - 1) =
        (v.q ^ (w_T v).asIdeal.inertiaDeg (𝓞 F₀) - 1) ^ {u : New.FinPlace H | u.below F₀ = v}.ncard := by
      rw [Finset.prod_congr rfl fun w hw ↦ by rw [hqw_const w (Finset.mem_filter.1 hw).2],
        Finset.prod_const, hcard_eq]
    rw [hprod_fib, norm_pow, Nat.cast_pow]
    congr 1
    have hcast : (1 : ℂ) - (v.q : ℂ) ^ (w_T v).asIdeal.inertiaDeg (𝓞 F₀) =
        Complex.ofReal ((1 : ℝ) - ((v.q ^ (w_T v).asIdeal.inertiaDeg (𝓞 F₀) : ℕ) : ℝ)) := by
      simp [Complex.ofReal_sub]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hq_ge)), Nat.cast_sub hq_ge, Nat.cast_one]
  have hnorm_T_F :
      ‖∏ v ∈ T_F, (1 - (v.q : ℂ) ^ (wp_T v).asIdeal.inertiaDeg (𝓞 F₀)) ^
          {u : New.FinPlace F | u.below F₀ = v}.ncard‖ =
      ((∏ u ∈ (hT_fin.image π).toFinset, (u.q - 1) : ℕ) : ℝ) := by
    rw [Complex.norm_prod]
    have hT_F_above (u : New.FinPlace F) : u ∈ π '' T ↔ u.below F₀ ∈ T_F := by
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hb : (π w).below F₀ = w.below F₀ := by
          apply HeightOneSpectrum.ext; ext x
          change algebraMap (𝓞 F₀) (𝓞 F) x ∈ (π w).asIdeal ↔ _
          change algebraMap (𝓞 F) (𝓞 H) (algebraMap (𝓞 F₀) (𝓞 F) x) ∈ w.asIdeal ↔ _
          rw [← IsScalarTower.algebraMap_apply (𝓞 F₀) (𝓞 F) (𝓞 H)]
          rfl
        rw [hb]; exact (hT_above w).1 hw
      · intro hu
        obtain ⟨w, hw_below⟩ := New.FinPlace.comap_surjective (algebraMap F H) u
        refine ⟨w, (hT_above w).2 ?_, hw_below⟩
        have hb : w.below F₀ = u.below F₀ := by
          rw [← hw_below]
          apply HeightOneSpectrum.ext; ext x
          change algebraMap (𝓞 F₀) (𝓞 H) x ∈ w.asIdeal ↔
            algebraMap (𝓞 F) (𝓞 H) (algebraMap (𝓞 F₀) (𝓞 F) x) ∈ w.asIdeal
          rw [← IsScalarTower.algebraMap_apply (𝓞 F₀) (𝓞 F) (𝓞 H)]
        rwa [hb]
    have hpart : ∏ u ∈ (hT_fin.image π).toFinset, (u.q - 1) =
        ∏ v ∈ T_F, ∏ u ∈ (hT_fin.image π).toFinset.filter (fun u ↦ u.below F₀ = v), (u.q - 1) := by
      rw [← Finset.prod_biUnion (fun v₁ _ v₂ _ hne ↦
        Finset.disjoint_left.2 fun u hu₁ hu₂ ↦
          hne ((Finset.mem_filter.1 hu₁).2.symm.trans (Finset.mem_filter.1 hu₂).2))]
      congr 1
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨fun hu ↦ ⟨u.below F₀, (hT_F_above u).1 hu, hu, rfl⟩, fun ⟨_, _, hu, _⟩ ↦ hu⟩
    rw [hpart, Nat.cast_prod]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hqu_const (u : New.FinPlace F) (hu : u.below F₀ = v) :
        u.q = v.q ^ (wp_T v).asIdeal.inertiaDeg (𝓞 F₀) := by
      obtain ⟨σ, hσ⟩ := New.FinPlace.exists_gal_comap_eq (K := F₀) (L := F) ((hbelow_T v hv).2.trans hu.symm)
      have h1 : u.q = (wp_T v).q := by rw [← hσ]; exact q_comap_ringEquiv (wp_T v) σ.toRingEquiv
      rw [h1, q_eq_pow_inertiaDeg_below (F := F₀) (wp_T v), (hbelow_T v hv).2]
    have hcard_eq : ((hT_fin.image π).toFinset.filter (fun u ↦ u.below F₀ = v)).card =
        {u : New.FinPlace F | u.below F₀ = v}.ncard := by
      have hcoe : (↑((hT_fin.image π).toFinset.filter fun u ↦ u.below F₀ = v) : Set (New.FinPlace F)) =
          {u : New.FinPlace F | u.below F₀ = v} := by
        ext u; simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hT_F_above u).2 (h ▸ hv), h⟩⟩
      rw [← Set.ncard_coe_finset, hcoe]
    have hq_ge : 1 ≤ v.q ^ (wp_T v).asIdeal.inertiaDeg (𝓞 F₀) :=
      Nat.one_le_pow _ _ (Nat.pos_of_ne_zero v.q_ne_zero)
    have hprod_fib : ∏ u ∈ (hT_fin.image π).toFinset.filter (fun u ↦ u.below F₀ = v), (u.q - 1) =
        (v.q ^ (wp_T v).asIdeal.inertiaDeg (𝓞 F₀) - 1) ^ {u : New.FinPlace F | u.below F₀ = v}.ncard := by
      rw [Finset.prod_congr rfl fun u hu ↦ by rw [hqu_const u (Finset.mem_filter.1 hu).2],
        Finset.prod_const, hcard_eq]
    rw [hprod_fib, norm_pow, Nat.cast_pow]
    congr 1
    have hcast : (1 : ℂ) - (v.q : ℂ) ^ (wp_T v).asIdeal.inertiaDeg (𝓞 F₀) =
        Complex.ofReal ((1 : ℝ) - ((v.q ^ (wp_T v).asIdeal.inertiaDeg (𝓞 F₀) : ℕ) : ℝ)) := by
      simp [Complex.ofReal_sub]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hq_ge)), Nat.cast_sub hq_ge, Nat.cast_one]
  -- Combine `hdepl_prod`, `hsmooth_L`, `hnorm_T_H`, `hnorm_T_F`, and `halg`!
  have hQ_pos : (0 : ℝ) < (hasseUnitIndex H : ℝ) := Nat.cast_pos.2 (hasseUnitIndex_pos H)
  have hw_pos : (0 : ℝ) < (NumberField.Units.torsionOrder H : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (NumberField.Units.torsionOrder_ne_zero H))
  have hTF_pos : (0 : ℝ) < ((∏ u ∈ (hT_fin.image π).toFinset, (u.q - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Finset.prod_pos fun u _ ↦ Nat.sub_pos_of_lt u.one_lt_q)
  have hcancel_ne : ((hasseUnitIndex H * NumberField.Units.torsionOrder H : ℕ) : ℝ) *
      ((∏ u ∈ (hT_fin.image π).toFinset, (u.q - 1) : ℕ) : ℝ) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero (mul_ne_zero hQ_pos.ne' hw_pos.ne') hTF_pos.ne'
  apply mul_right_cancel₀ hcancel_ne
  -- Factor the LHS norm into `B_F`-depletion × `T_F`-smoothed `L(0)`.
  have hsplit_lhs :
      (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F₀) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ((∏ v ∈ B_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
           (∏ v ∈ T_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)) =
      (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F₀) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ∏ v ∈ B_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
      (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F₀) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ((∏ v ∈ T_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ _ ↦ by ring
  have hnorm_smooth := congrArg norm hsmooth_L
  rw [norm_mul, norm_mul, hnorm_T_F, hnorm_T_H, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hnorm_smooth
  have halg_R : (Nat.card (M ⧸ New.OddPart.RitterWeiss.Tate.normImage
        (New.OddPart.RitterWeiss.Tate.cmConjugation F₀ H) M) : ℝ) *
      (((hasseUnitIndex H * NumberField.Units.torsionOrder H : ℕ) : ℝ) *
        ((∏ u ∈ (hT_fin.image π).toFinset, (u.q - 1) : ℕ) : ℝ)) =
      (2 : ℝ) ^ ((U_fix.filter fun w ↦ w.asIdeal.ramificationIdx (𝓞 F) = 1).card +
        Module.finrank ℚ F) *
      (relativeClassNumber H : ℝ) * ((∏ w ∈ hT_fin.toFinset, (w.q - 1) : ℕ) : ℝ) := by
    have h1 : ((Nat.card (M ⧸ New.OddPart.RitterWeiss.Tate.normImage
        (New.OddPart.RitterWeiss.Tate.cmConjugation F₀ H) M) *
        (hasseUnitIndex H * NumberField.Units.torsionOrder H) *
        (∏ u ∈ (hT_fin.image π).toFinset, (u.q - 1)) : ℕ) : ℝ) =
      ((2 ^ ((U_fix.filter fun w ↦ w.asIdeal.ramificationIdx (𝓞 F) = 1).card +
          Module.finrank ℚ F) *
        relativeClassNumber H * (∏ w ∈ hT_fin.toFinset, (w.q - 1)) : ℕ) : ℝ) := by
      exact_mod_cast halg
    push_cast at h1 ⊢
    linarith
  rw [hsplit_lhs, norm_mul, hdepl_prod, norm_pow, Complex.norm_ofNat, halg_R]
  have hstep :
      (2 : ℝ) ^ (U_fix.filter fun w ↦ w.asIdeal.ramificationIdx (𝓞 F) = 1).card *
      ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F₀) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ((∏ v ∈ T_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ *
      (((hasseUnitIndex H * NumberField.Units.torsionOrder H : ℕ) : ℝ) *
        ((∏ u ∈ (hT_fin.image π).toFinset, (u.q - 1) : ℕ) : ℝ)) =
      (2 : ℝ) ^ (U_fix.filter fun w ↦ w.asIdeal.ramificationIdx (𝓞 F) = 1).card *
      ((‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F₀) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ((∏ v ∈ T_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ *
        ((∏ u ∈ (hT_fin.image π).toFinset, (u.q - 1) : ℕ) : ℝ)) *
        ((hasseUnitIndex H * NumberField.Units.torsionOrder H : ℕ) : ℝ)) := by ring
  rw [hstep, hnorm_smooth, pow_add]
  have hQw_ne : (hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hQw_ne]
  ring

/-- In any abelian CM extension `H / F₀` (`U`, `c`, `U_plus`, `F₀` totally real), a finite place
`w` of `H` is fixed by `cmConjugation F₀ H` iff `c` lies in the decomposition group of `w.below F₀`. -/
theorem cmConjugation_smul_eq_iff_mem_decomp
    {F₀ H : Type} [Field F₀] [New.EmbeddedNumberField F₀] [IsTotallyReal F₀]
    [Field H] [New.EmbeddedNumberField H] [IsCMField H]
    [Algebra F₀ H] [IsScalarTower F₀ H New.Ω] [IsGalois F₀ H]
    [Algebra F₀ (maximalRealSubfield H)] [IsScalarTower F₀ (maximalRealSubfield H) H]
    [IsScalarTower F₀ (maximalRealSubfield H) New.Ω] [IsGalois F₀ (maximalRealSubfield H)]
    (U : OpenSubgroup Gal(New.Ω / F₀)) [U.toSubgroup.Normal] [New.IsProGalois U.toSubgroup H New.Ω]
    [IsMulCommutative (Gal(New.Ω / F₀) ⧸ U.toSubgroup)]
    {c : Gal(New.Ω / F₀) ⧸ U.toSubgroup} (hc1 : c ≠ 1)
    (U_plus : OpenSubgroup Gal(New.Ω / F₀)) [U_plus.toSubgroup.Normal]
    [New.IsProGalois U_plus.toSubgroup (maximalRealSubfield H) New.Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    (w : New.FinPlace H) :
    New.OddPart.RitterWeiss.Tate.cmConjugation F₀ H • w = w ↔
      c ∈ (New.decompGroup Gal(New.Ω / F₀) (New.placeOver (w.below F₀))).map
        (QuotientGroup.mk' U.toSubgroup) := by
  let F := maximalRealSubfield H
  let v := w.below F₀
  let A := New.placeOver v
  obtain ⟨w₁, hw₁, hw₁_below⟩ := v.isPlaceOver_placeOver.exists_above (L := H)
  have hU_eq_fix := (New.eq_fixingSubgroup_of_isProGalois (Γ := Gal(New.Ω / F₀)) (K := F₀) (L := H)
    (V := U.toSubgroup)).1
  have hUp_eq_fix := (New.eq_fixingSubgroup_of_isProGalois (Γ := Gal(New.Ω / F₀)) (K := F₀)
    (L := F) (V := U_plus.toSubgroup)).1
  have hsmul (z : New.FinPlace H) : New.OddPart.RitterWeiss.Tate.cmConjugation F₀ H • z = star z := by
    have h1 := GroundTheory.Global.AdeleBaseChange.comapPrime_eq_inv_smul
      (New.OddPart.RitterWeiss.Tate.cmConjugation F₀ H) z
    have hinv : (New.OddPart.RitterWeiss.Tate.cmConjugation F₀ H)⁻¹ =
        New.OddPart.RitterWeiss.Tate.cmConjugation F₀ H :=
      inv_eq_of_mul_eq_one_left New.OddPart.RitterWeiss.Tate.cmConjugation_sq
    rw [hinv] at h1; exact h1.symm
  -- Lift `c` to `γ : Gal(Ω / F₀)` acting as `star` on `H`.
  obtain ⟨γ, hγc⟩ := QuotientGroup.mk_surjective c
  have hγ_Up : γ ∈ U_plus.toSubgroup := by
    rw [hU_plus, Subgroup.mem_comap, QuotientGroup.mk'_apply, hγc]
    exact Subgroup.mem_zpowers c
  have hγ_fixF : ∀ y : F, γ (algebraMap F New.Ω y) = algebraMap F New.Ω y := fun y ↦ by
    rw [hUp_eq_fix] at hγ_Up
    exact hγ_Up ⟨algebraMap F New.Ω y, y, rfl⟩
  have hγ_notU : γ ∉ U.toSubgroup := fun hU ↦ hc1 (hγc.symm.trans ((QuotientGroup.eq_one_iff γ).2 hU))
  let γF : Gal(New.Ω / F) := { γ.toRingEquiv with commutes' := hγ_fixF }
  have hτ_eq : γF.restrictNormal H = IsCMField.complexConj H := by
    induction hτg : γF.restrictNormal H using New.Cohomology.gal_maximalReal_induction with
    | h_one =>
      exfalso; apply hγ_notU; rw [hU_eq_fix]
      rintro ⟨_, y, rfl⟩
      have hcomm := γF.restrictNormal_commutes H y
      rw [hτg, AlgEquiv.one_apply] at hcomm; exact hcomm.symm
    | h_conj => rfl
  have hγ_star (y : H) : γ (algebraMap H New.Ω y) = algebraMap H New.Ω (star y) := by
    have hcomm := γF.restrictNormal_commutes H y
    rw [hτ_eq] at hcomm; exact hcomm.symm
  -- `star w = w ↔ star w₁ = w₁` (since `w` and `w₁` are `Gal(H / F₀)`-conjugate and `star` is central).
  have hstar_equiv : star w = w ↔ star w₁ = w₁ := by
    obtain ⟨τ, hτ⟩ := New.FinPlace.exists_gal_comap_eq (K := F₀) (L := H) hw₁_below
    have hcomm := New.OddPart.RitterWeiss.Tate.cmConjugation_commutes (F := F₀) τ
    have h2 : w₁.comap (τ : H →+* H) = τ⁻¹ • w₁ :=
      GroundTheory.Global.AdeleBaseChange.comapPrime_eq_inv_smul τ w₁
    have hw_eq : w = τ⁻¹ • w₁ := hτ.symm.trans h2
    rw [hw_eq, ← hsmul, ← hsmul, ← mul_smul, hcomm.inv_right.eq, mul_smul]
    exact ⟨fun h ↦ by simpa using congrArg (τ • ·) h, fun h ↦ congrArg (τ⁻¹ • ·) h⟩
  rw [hsmul, hstar_equiv]
  constructor
  · intro hstar_w₁
    -- `γ • A` also lies over `w₁` (since `γ` acts as `star` on `H` and `star w₁ = w₁`).
    have hγA_over : New.IsPlaceOver (γ • A) w₁ := fun x ↦ by
      have h1 := New.smul_apply_smul_lt_one_iff (A := A) γ (x := algebraMap H New.Ω (star (x : H)))
      have h2 : γ • algebraMap H New.Ω (star (x : H)) = algebraMap H New.Ω (x : H) := by
        change γ (algebraMap H New.Ω (star (x : H))) = _
        rw [hγ_star, star_star]
      rw [h2] at h1
      rw [h1, ← New.coe_star_ringOfIntegers x, hw₁ (star x), ← New.mem_star_place, hstar_w₁]
    -- By transitivity of `U = Gal(Ω / H)` on places over `w₁`, there is `u ∈ U` with `u • (γ • A) = A`.
    obtain ⟨⟨u, huU⟩, hu_eq⟩ := hγA_over.exists_smul (Γ := U.toSubgroup) hw₁
    refine ⟨u * γ, ?_, ?_⟩
    · change (u * γ) • A = A
      rw [mul_smul]
      exact hu_eq
    · rw [map_mul, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff u).2 huU, one_mul,
        QuotientGroup.mk'_apply, hγc]
  · rintro ⟨δ, hδD, hδc⟩
    have hδ_Up : δ ∈ U_plus.toSubgroup := by
      rw [hU_plus, Subgroup.mem_comap, QuotientGroup.mk'_apply]
      exact hδc.symm ▸ Subgroup.mem_zpowers c
    have hδ_fixF : ∀ y : F, δ (algebraMap F New.Ω y) = algebraMap F New.Ω y := fun y ↦ by
      rw [hUp_eq_fix] at hδ_Up
      exact hδ_Up ⟨algebraMap F New.Ω y, y, rfl⟩
    have hδ_notU : δ ∉ U.toSubgroup := fun hU ↦ hc1 (hδc.symm.trans ((QuotientGroup.eq_one_iff δ).2 hU))
    let δF : Gal(New.Ω / F) := { δ.toRingEquiv with commutes' := hδ_fixF }
    have hτδ : δF.restrictNormal H = IsCMField.complexConj H := by
      induction hτg : δF.restrictNormal H using New.Cohomology.gal_maximalReal_induction with
      | h_one =>
        exfalso; apply hδ_notU; rw [hU_eq_fix]
        rintro ⟨_, y, rfl⟩
        have hcomm := δF.restrictNormal_commutes H y
        rw [hτg, AlgEquiv.one_apply] at hcomm; exact hcomm.symm
      | h_conj => rfl
    apply HeightOneSpectrum.ext; ext y
    rw [New.mem_star_place, ← hw₁ (star y), ← hw₁ y, New.coe_star_ringOfIntegers]
    have hδ_star : δ (algebraMap H New.Ω (y : H)) = algebraMap H New.Ω (star (y : H)) := by
      have hcomm := δF.restrictNormal_commutes H (y : H)
      rw [hτδ] at hcomm; exact hcomm.symm
    rw [← hδ_star]
    have hδA : δ • A = A := MulAction.mem_stabilizer_iff.1 hδD
    have hval := New.smul_apply_smul_lt_one_iff (A := A) δ (x := algebraMap H New.Ω (y : H))
    rw [hδA] at hval; exact hval

/-- **Unconditional dyadic cyclotomic-layer DKSW Lemma 2.12–2.13 cone-order identity
(ACTUAL `DyadicLayerIndex.lean` cone `M`, ZERO `hformula`, ZERO `hreg`!):**
for EVERY CM field `E`, EVERY layer `b : ℕ`, EVERY `IsRelSymbol 2 E η`, EVERY smoothing prime
`𝔮 : FinPlace E⁺` with `η 𝔮 ≠ 0` and `∀ r, r.Prime → (r : 𝓞 E⁺) ∈ 𝔮 → [E⁺ : ℚ] + 1 < r`, and
ANY compatible fundamental classes `(z, p, h)` defining `DyadicLayerIndex`'s fixed-dyadic cone `M`:
the product over ALL odd characters `ψ` of `Gal(H_b / E⁺)` of the `S_2_fixed`-depleted,
`𝔮`-smoothed `L(0, ψ)` has complex norm EQUAL to `Nat.card (M ⧸ normImage c M)`! -/
theorem norm_prod_odd_smoothed_fixed_dyadic_L_zero_eq_card_layer_cone
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (b : ℕ) (prime : New.FinPlace (maximalRealSubfield E))
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : letI : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
          New.OddPart.IsRelSymbol 2 E η)
    (hηq : η prime.asIdeal ≠ 0)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ prime.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r) :
    letI : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
    letI : Algebra (maximalRealSubfield E) (New.OddPart.layerField 2 E b) :=
      New.OddPart.RitterWeiss.Tate.layerBaseAlgebra b
    let base := maximalRealSubfield E
    let H := New.OddPart.layerField 2 E b
    let fixed := New.OddPart.RitterWeiss.Tate.cmFixedPlaces base
      (New.OddPart.RitterWeiss.Tate.dyadicPlaces (E := E) b)
    let arch := (Finset.univ : Finset (InfinitePlace H))
    let smoothAt := New.OddPart.layerPlacesAbove 2 E b prime
    let w₀ := New.OddPart.RitterWeiss.Tate.layerRealPlace (ℓ := 2) (E := E) b
    let i₀ : fixed ⊕ arch := Sum.inr ⟨w₀, Finset.mem_univ _⟩
    let D := New.OddPart.RitterWeiss.Tate.orbitDecomposition (F := base) fixed arch i₀
    let emb := New.OddPart.RitterWeiss.Tate.orbitEmbedding (F := base) fixed arch i₀
    let U := layerPlusSubgroup 2 E b
    let c := layerPlusConj 2 E b
    let _ : Finite (Gal(New.Ω / base) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
    let B_F := ((New.placesDividing base 2).toFinite.toFinset).filter fun v ↦
      c ∈ (New.decompGroup Gal(New.Ω / base) (New.placeOver v)).map (QuotientGroup.mk' U.toSubgroup)
    ∀ (z : New.Z2 (New.OddPart.RitterWeiss.Tate.galoisClassRep base H))
      (p : ∀ j, New.Z2 (New.OddPart.RitterWeiss.Tate.orbitLocalRep (F := base) fixed arch i₀ j))
      (h : ∀ j, New.OddPart.RitterWeiss.Tate.CompatibleClasses (p j) z
        (New.OddPart.RitterWeiss.Tate.subgroupIncl (D j)) (emb j)),
      let u := New.OddPart.RitterWeiss.Tate.cmFixedResidualCoefficient
        (New.OddPart.RitterWeiss.Tate.dyadicPlaces (E := E) b)
        (New.OddPart.RitterWeiss.Tate.dyadicPlaces_stable (E := E) b)
        smoothAt (New.OddPart.RitterWeiss.Tate.layerSmoothing_stable (E := E) b prime)
      let M := New.OddPart.RitterWeiss.Tate.AssembledModule z D p emb h u
      let cAut := New.OddPart.RitterWeiss.Tate.layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
      ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ((∏ v ∈ B_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
           (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) prime.asIdeal * (prime.q : ℂ)) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ =
        (Nat.card (M ⧸ New.OddPart.RitterWeiss.Tate.normImage cAut M) : ℝ) := by
  let : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
  let : Algebra (maximalRealSubfield E) (New.OddPart.layerField 2 E b) :=
    New.OddPart.RitterWeiss.Tate.layerBaseAlgebra b
  intro base H fixed arch smoothAt w₀ i₀ D emb U c hFinG hFintypeHom B_F z p h u M cAut
  have := IsScalarTower.of_algebraMap_eq (R := base) (S := H) (A := New.Ω) fun _ ↦ rfl
  have := IsScalarTower.of_algebraMap_eq (R := base) (S := maximalRealSubfield H) (A := H) fun _ ↦ rfl
  have := New.OddPart.RitterWeiss.Tate.isGalois_layer_over_real (ℓ := 2) (E := E) b
  have hq_not2 : (2 : 𝓞 base) ∉ prime.asIdeal := by
    intro h2
    have hbad : Module.finrank ℚ base + 1 < 2 := hchar 2 Nat.prime_two (by simpa using h2)
    have hpos : 0 < Module.finrank ℚ base := Module.finrank_pos
    omega
  have hB_F_decomp : ∀ v ∈ B_F,
      c ∈ (New.decompGroup Gal(New.Ω / base) (New.placeOver v)).map (QuotientGroup.mk' U.toSubgroup) :=
    fun _ hv ↦ (Finset.mem_filter.1 hv).2
  have hfixed_above : ∀ w : New.FinPlace H, w ∈ fixed ↔ w.below base ∈ B_F := by
    intro w
    simp only [fixed, New.OddPart.RitterWeiss.Tate.cmFixedPlaces, Finset.mem_filter, B_F,
      Set.Finite.mem_toFinset]
    have hdyad : w ∈ New.OddPart.RitterWeiss.Tate.dyadicPlaces (E := E) b ↔
        w.below base ∈ New.placesDividing base 2 := by
      have h1 : (w ∈ (New.OddPart.RitterWeiss.Tate.dyadicPlaces (E := E) b : Set (New.FinPlace H))) ↔
          w ∈ New.placesDividing H 2 := by
        rw [New.OddPart.RitterWeiss.Tate.dyadicPlaces_coe]
      change w ∈ (New.OddPart.RitterWeiss.Tate.dyadicPlaces (E := E) b : Set (New.FinPlace H)) ↔ _
      rw [h1]
      change (2 : 𝓞 H) ∈ w.asIdeal ↔ (2 : 𝓞 base) ∈ (w.below base).asIdeal
      change (2 : 𝓞 H) ∈ w.asIdeal ↔ algebraMap (𝓞 base) (𝓞 H) (2 : 𝓞 base) ∈ w.asIdeal
      rw [map_ofNat]
    rw [hdyad, cmConjugation_smul_eq_iff_mem_decomp U (layerPlusConj_ne_one b)
      (layerPlusMaxRealSubgroup 2 E b) rfl w]
  have hT_unr : ∀ v ∈ ({prime} : Finset (New.FinPlace base)),
      New.inertiaGroup Gal(New.Ω / base) (New.placeOver v) ≤ U.toSubgroup := by
    intro v hv
    rw [Finset.mem_singleton.1 hv]
    exact (layerPlusHom_frob_eq_of_relSymbol hη b (v := prime) hηq).1
  have hdisj : Disjoint (↑(New.OddPart.RitterWeiss.Tate.dyadicPlaces (E := E) b) : Set (New.FinPlace H))
      smoothAt := by
    rw [New.OddPart.RitterWeiss.Tate.dyadicPlaces_coe]
    exact New.OddPart.disjoint_placesDividing_layerPlacesAbove hq_not2
  have hT_above : ∀ w : New.FinPlace H, w ∈ smoothAt ↔ w.below base ∈ ({prime} : Finset (New.FinPlace base)) := by
    intro w
    simp only [smoothAt, Finset.mem_singleton]
    rfl
  have hsmooth : ∀ ζ : Hˣ, IsOfFinOrder ζ → ζ ∈ New.smoothUnits H smoothAt → ζ = 1 := by
    intro ζ ht hm
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 ht
    exact congrArg Subtype.val (New.OddPart.smoothUnits_torsionFree_above_prime (b := b) hη hηq hchar
      ⟨ζ, hm⟩ n hn (Subtype.ext hpow))
  have hc_eq : cAut = New.OddPart.RitterWeiss.Tate.cmConjugation base H :=
    AlgEquiv.ext (New.OddPart.twistAutLayerField_star b)
  have hmain := norm_prod_odd_smoothed_depleted_L_zero_eq_card_cm_fixed_cone
    (F₀ := base) (H := H) U (layerPlusConj_mul_self b) (layerPlusConj_ne_one b)
    (layerPlusMaxRealSubgroup 2 E b) rfl
    B_F hB_F_decomp (New.OddPart.RitterWeiss.Tate.dyadicPlaces (E := E) b) hfixed_above
    (New.OddPart.RitterWeiss.Tate.dyadicPlaces_stable (E := E) b)
    w₀ {prime} hT_unr smoothAt (New.OddPart.finite_layerPlacesAbove b prime) hT_above
    (New.OddPart.RitterWeiss.Tate.layerSmoothing_stable (E := E) b prime) hdisj hsmooth z p h
  have hprod_sing :
      (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ((∏ v ∈ B_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
           (∏ v ∈ ({prime} : Finset (New.FinPlace base)),
             (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)) =
      ∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ((∏ v ∈ B_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
           (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) prime.asIdeal * (prime.q : ℂ)) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0) :=
    Finset.prod_congr rfl fun ψ _ ↦ by simp
  rw [← hprod_sing, hc_eq]
  exact hmain

end RamifiedInertDepletionAndDyadicH5

/-! ## Part 3: Exact `E-RW` `markedFiniteSquare` Minus-Cone Order & Subfield DKSW Lemmas 2.11–2.13 -/

section MarkedFiniteSquareIndex

open New.OddPart.RitterWeiss New.OddPart.RitterWeiss.Tate

private abbrev mfsUpper {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :=
  let w := markedFinitePlace (F := F) A base h j
  (Rep.ind (MulAction.stabilizer (K ≃ₐ[F] K) w).subtype
    (Rep.of (action (localFundamentalCocycle F w)))).ρ.asModule

private abbrev mfsLower {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :=
  let w := markedFinitePlace (F := F) A base h j
  (Rep.ind (MulAction.stabilizer (K ≃ₐ[F] K) w).subtype
    (Rep.of (Representation.leftRegular ℤ (MulAction.stabilizer (K ≃ₐ[F] K) w)))).ρ.asModule

private local instance mfsUpperAdd {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :
    AddCommGroup (mfsUpper (F := F) A base h j) := inferInstance

private local instance mfsUpperModule {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :
    Module (MonoidAlgebra ℤ (K ≃ₐ[F] K)) (mfsUpper (F := F) A base h j) := inferInstance

private local instance mfsLowerAdd {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :
    AddCommGroup (mfsLower (F := F) A base h j) := inferInstance

private local instance mfsLowerModule {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :
    Module (MonoidAlgebra ℤ (K ≃ₐ[F] K)) (mfsLower (F := F) A base h j) := inferInstance

/-- **Exact minus-cone cardinality on `E-RW`'s canonical `markedFiniteSquare`** for ANY finite CM
Galois extension `K / F`, ANY Galois-stable `B ⊆ D` fixed pointwise by complex conjugation
`cmConjugation F K` (in particular `B = ∅` and `B = cmFixedPlaces F D`), and ANY finite
Galois-stable smoothing set `T` disjoint from `B`. -/
theorem markedFiniteSquare_minus_finite_and_card_eq
    {F K : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Field K] [NumberField K] [IsCMField K] [Algebra F K] [IsGalois F K]
    {B D : Finset (New.FinPlace K)}
    (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (T : Set (New.FinPlace K)) (hT_fin : T.Finite)
    (hB : ∀ (g : K ≃ₐ[F] K) v, v ∈ B → g • v ∈ B)
    (hB_fix : ∀ v ∈ B, cmConjugation F K • v = v)
    (hT : ∀ (g : K ≃ₐ[F] K) v, v ∈ T → g • v ∈ T)
    (h : B ⊆ D) (hdisj : Disjoint (↑B : Set (New.FinPlace K)) T) :
    let allArch : Finset (InfinitePlace K) := Finset.univ
    let hA : ∀ (g : K ≃ₐ[F] K) v, v ∈ allArch → g • v ∈ allArch := fun _ _ _ ↦ Finset.mem_univ _
    let M := Nabla (markedFiniteSquare (F := F) allArch base T hB hA hT h)
    let c := cmConjugation F K
    let R := Additive (New.IdeleRayClassGroup K (↑B : Set (New.FinPlace K)) T) ⧸
      rayNorm (galoisClassRep F K) (New.rayIdeleSubgroup K (↑B : Set (New.FinPlace K)) T) c
    Finite (M ⧸ normImage c M) ∧
      Nat.card (M ⧸ normImage c M) =
        Nat.card R * 2 ^ (B.card + Fintype.card (InfinitePlace K) - 1) := by
  intro allArch hA M c R
  let w₀ : InfinitePlace K := Classical.choice inferInstance
  let i₀ : B ⊕ allArch := Sum.inr ⟨w₀, Finset.mem_univ w₀⟩
  let _ : Nonempty (exceptionalOrbits (F := F) B allArch) := ⟨orbitOf B allArch i₀⟩
  let w := markedFinitePlace (F := F) allArch base h
  let S' := fun j ↦ MulAction.stabilizer (K ≃ₐ[F] K) (w j)
  let emb' := fun j ↦ placeIntertwiner (F := F) (w j)
  let u := localizedResidualCoefficient B allArch T hB hA hT (fun v _ ↦ IsTotallyComplex.isComplex v)
  have hfix : ∀ j, c ∈ (S' j).normalCore := by
    intro j g
    change (g * c * g⁻¹) • w j = w j
    rw [← (cmConjugation_commutes g).eq, _root_.mul_inv_cancel_right]
    obtain ⟨i, hi⟩ := markedFinitePlace_mem allArch base h hB hA j
    dsimp only [w]
    rw [← hi]
    cases i with
    | inl v => exact congrArg Sum.inl (hB_fix v.1 v.2)
    | inr v => exact congrArg Sum.inr (cmConjugation_fixes v.1)
  have hcard_cosets :
      Nat.card (Σ j, (K ≃ₐ[F] K) ⧸ S' j) = B.card + Fintype.card (InfinitePlace K) := by
    let D₀ := orbitDecomposition (F := F) B allArch i₀
    have hcos_eq (j : exceptionalOrbits (F := F) B allArch) :
        Nat.card ((K ≃ₐ[F] K) ⧸ S' j) = Nat.card ((K ≃ₐ[F] K) ⧸ D₀ j) := by
      obtain ⟨t, ht⟩ := exists_smul_orbitPlace_eq_markedFinitePlace (F := F) allArch base i₀ h j
      have hmul : ∀ (a b : K ≃ₐ[F] K),
          QuotientGroup.mk (s := S' j) a = QuotientGroup.mk (s := S' j) b ↔
            QuotientGroup.mk (s := D₀ j) (a * t) = QuotientGroup.mk (s := D₀ j) (b * t) := by
        intro a b
        rw [QuotientGroup.eq, QuotientGroup.eq]
        change (a⁻¹ * b) • w j = w j ↔ ((a * t)⁻¹ * (b * t)) • orbitPlace B allArch i₀ j =
          orbitPlace B allArch i₀ j
        dsimp only [w]
        rw [← ht, mul_inv_rev, mul_assoc, ← mul_assoc t⁻¹, mul_smul, mul_smul, mul_smul,
          ← mul_smul t⁻¹]
        constructor
        · intro h1
          have h2 := congrArg (t⁻¹ • ·) h1
          simpa [mul_smul] using h2
        · intro h1
          have h2 := congrArg (t • ·) h1
          simpa [mul_smul] using h2
      let e : ((K ≃ₐ[F] K) ⧸ S' j) ≃ ((K ≃ₐ[F] K) ⧸ D₀ j) :=
        Equiv.ofBijective
          (Quotient.lift (fun a : K ≃ₐ[F] K ↦ QuotientGroup.mk (s := D₀ j) (a * t))
            (fun a b hab ↦ (hmul a b).1 (Quotient.sound hab)))
          ⟨fun x y hxy ↦ by
              induction x using QuotientGroup.induction_on with
              | H a =>
                induction y using QuotientGroup.induction_on with
                | H b => exact (hmul a b).2 hxy,
            fun y ↦ by
              induction y using QuotientGroup.induction_on with
              | H b =>
                refine ⟨QuotientGroup.mk (b * t⁻¹), ?_⟩
                change QuotientGroup.mk (s := D₀ j) (b * t⁻¹ * t) = QuotientGroup.mk b
                rw [_root_.inv_mul_cancel_right]⟩
      exact Nat.card_congr e
    have hsigma :
        Nat.card (Σ j, (K ≃ₐ[F] K) ⧸ S' j) = Nat.card (Σ j, (K ≃ₐ[F] K) ⧸ D₀ j) := by
      let : Fintype (exceptionalOrbits (F := F) B allArch) := Fintype.ofFinite _
      let (j : exceptionalOrbits (F := F) B allArch) : Fintype ((K ≃ₐ[F] K) ⧸ S' j) :=
        Fintype.ofFinite _
      let (j : exceptionalOrbits (F := F) B allArch) : Fintype ((K ≃ₐ[F] K) ⧸ D₀ j) :=
        Fintype.ofFinite _
      simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simpa [Nat.card_eq_fintype_card] using hcos_eq j
    rw [hsigma]
    let roster := exceptionalCosetEquiv B allArch i₀ hB hA
    rw [Nat.card_congr roster, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe,
      Fintype.card_coe, Finset.card_univ]
  have hsup : (⨆ j, LinearMap.range (inducedCoefficient S' emb' j)) =
      ⨆ j, LinearMap.range (inducedCoefficient (orbitDecomposition (F := F) B allArch i₀)
        (orbitEmbedding B allArch i₀) j) :=
    iSup_congr fun j ↦ by
      obtain ⟨t, ht⟩ := exists_smul_orbitPlace_eq_markedFinitePlace (F := F) allArch base i₀ h j
      exact (range_inducedCoefficient_eq_of_smul (F := F) (orbitPlace (F := F) B allArch i₀) w j j t
        ht).symm
  have hcard_M : Nat.card (M ⧸ normImage c M) =
      Nat.card R * 2 ^ (B.card + Fintype.card (InfinitePlace K) - 1) := by
    have h1 := card_assembled_minus S' (globalFundamentalCocycle F K)
      (fun j ↦ localFundamentalCocycle F (w j)) emb'
      (fun j ↦ compatible_localFundamentalCocycle_globalFundamentalCocycle F (w j)) u
      c cmConjugation_sq hfix
    rw [hcard_cosets, hsup] at h1
    have h2 := coneClassRayMinusEquiv (K := K) (ρ := galoisClassRep F K)
      (orbitDecomposition (F := F) B allArch i₀) (orbitEmbedding B allArch i₀) u B allArch
      (New.rayIdeleSubgroup K (↑B : Set (New.FinPlace K)) T)
      (fun v hv _ ⟨x, hx⟩ ↦ hx ▸ locIdele_mem_rayIdeleSubgroup_of_mem_left hdisj hv _)
      (translatedPlace B allArch i₀ hB hA)
      (translatedPlace_cover B allArch i₀ hB hA)
      (exceptional_local_range B allArch i₀ hB hA)
      (residualCoefficient_range _ _ _ _ _ _) c
    exact h1.trans (congrArg (· * _) (Nat.card_congr h2.toEquiv))
  let : Finite (New.IdeleRayClassGroup K (↑B : Set (New.FinPlace K)) T) :=
    New.finite_ideleRayClassGroup hT_fin
  let : Finite (Additive (New.IdeleRayClassGroup K (↑B : Set (New.FinPlace K)) T)) :=
    inferInstanceAs (Finite (New.IdeleRayClassGroup K (↑B : Set (New.FinPlace K)) T))
  let : Finite R := Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have hR_ne : Nat.card R ≠ 0 := Nat.card_pos.ne'
  exact ⟨Nat.finite_of_card_ne_zero (hcard_M ▸ mul_ne_zero hR_ne (by positivity)), hcard_M⟩

/-- **Exact unconditional `ℕ` cone-order identity on `E-RW`'s canonical `markedFiniteSquare`**
(DKSW Lemma 2.12–2.13 directly on `markedFiniteSquare`, zero regulator determinants, valid for
`B = ∅`, `B = cmFixedPlaces F D`, and any CM-fixed `B ⊆ D`). -/
theorem card_markedFiniteSquare_minus_mul_eq
    {F K : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Field K] [NumberField K] [IsCMField K] [Algebra F K] [IsGalois F K]
    {B D : Finset (New.FinPlace K)}
    (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (T : Set (New.FinPlace K)) (hT_fin : T.Finite)
    (hB : ∀ (g : K ≃ₐ[F] K) v, v ∈ B → g • v ∈ B)
    (hB_fix : ∀ v ∈ B, cmConjugation F K • v = v)
    (hT : ∀ (g : K ≃ₐ[F] K) v, v ∈ T → g • v ∈ T)
    (h : B ⊆ D) (hdisj : Disjoint (↑B : Set (New.FinPlace K)) T)
    (hsmooth : ∀ ζ : Kˣ, IsOfFinOrder ζ → ζ ∈ New.smoothUnits K T → ζ = 1) :
    let allArch : Finset (InfinitePlace K) := Finset.univ
    let hA : ∀ (g : K ≃ₐ[F] K) v, v ∈ allArch → g • v ∈ allArch := fun _ _ _ ↦ Finset.mem_univ _
    let M := Nabla (markedFiniteSquare (F := F) allArch base T hB hA hT h)
    let Kplus := maximalRealSubfield K
    let π := FinPlace.below Kplus (L := K)
    Nat.card (M ⧸ normImage (cmConjugation F K) M) *
        (hasseUnitIndex K * NumberField.Units.torsionOrder K) *
        (∏ v ∈ (hT_fin.image π).toFinset, (v.q - 1)) =
      2 ^ ((B.filter fun w ↦ w.asIdeal.ramificationIdx (𝓞 Kplus) = 1).card +
            Module.finrank ℚ Kplus) *
        relativeClassNumber K *
        (∏ w ∈ hT_fin.toFinset, (w.q - 1)) := by
  intro allArch hA M Kplus π
  have hB_cm : cmFixedPlaces F B = B := Finset.filter_true_of_mem hB_fix
  have hray := (markedFiniteSquare_minus_finite_and_card_eq base T hT_fin hB hB_fix hT h hdisj).2
  have hs (x) (hx : x ∈ New.rayIdeleSubgroup K (↑B : Set (New.FinPlace K)) T) :
      star x ∈ New.rayIdeleSubgroup K (↑B : Set (New.FinPlace K)) T :=
    CMRay.transport_mem_ray (cmConjugation F K) (hB _) (hT _) (hT _) hx
  have hc := CMRay.card_ray_eq_minus_mul_real (K := K) (S := (↑B : Set (New.FinPlace K))) (T := T)
    (fun w hw ↦ hB_fix w hw) hs hsmooth
  dsimp only at hc
  rw [CMRay.comap_ray_real (S := (↑B : Set (New.FinPlace K))) hB] at hc
  have hcone :
      Nat.card (M ⧸ normImage (cmConjugation F K) M) *
          Nat.card (New.IdeleRayClassGroup Kplus (π '' ↑B) (π '' T)) =
        Nat.card (New.IdeleRayClassGroup K (↑B) T) *
          2 ^ (B.card + Fintype.card (InfinitePlace K) - 1) := by
    rw [hray, hc]; ac_rfl
  have hratio := card_ideleRayClassGroup_fixed_cm_ratio B hB hB_fix hT_fin hT hdisj hsmooth
  let B_ram := B.filter fun w ↦ w.asIdeal.ramificationIdx (𝓞 Kplus) = 2
  let B_inert := B.filter fun w ↦ w.asIdeal.ramificationIdx (𝓞 Kplus) = 1
  have hB_split : B_ram.card + B_inert.card = B.card := by
    have hnot : B.filter (fun w ↦ ¬ w.asIdeal.ramificationIdx (𝓞 Kplus) = 2) = B_inert := by
      ext w
      simp only [B_inert, Finset.mem_filter, and_congr_right_iff]
      intro hw
      have hcard := w.ncard_mul_ramificationIdx_mul_inertiaDeg (K := Kplus)
      rw [CMRay.fixed_place_fibre (hB_fix w hw), Set.ncard_singleton, one_mul,
        Algebra.IsQuadraticExtension.finrank_eq_two] at hcard
      rcases (Nat.dvd_prime Nat.prime_two).1 ⟨w.asIdeal.inertiaDeg (𝓞 Kplus), hcard.symm⟩ with h1 | h2
      · simp [h1]
      · simp [h2]
    rw [← hnot]
    exact Finset.card_filter_add_card_filter_not _
  have hinf_card : Fintype.card (InfinitePlace K) = Module.finrank ℚ Kplus := by
    rw [Fintype.card_congr (cmInfinitePlaceEquiv K)]
    symm
    simp [Kplus, ← NumberField.InfinitePlace.sum_mult_eq]
  have hinf_pos : 1 ≤ Module.finrank ℚ Kplus := Module.finrank_pos
  have hpow2 : 2 * 2 ^ (B.card + Fintype.card (InfinitePlace K) - 1) =
      2 ^ B_ram.card * 2 ^ (B_inert.card + Module.finrank ℚ Kplus) := by
    rw [hinf_card, ← pow_succ', ← pow_add]
    congr 1; omega
  let : Finite (New.IdeleRayClassGroup Kplus (π '' ↑B) (π '' T)) :=
    New.finite_ideleRayClassGroup (hT_fin.image π)
  have hpos : 0 < Nat.card (New.IdeleRayClassGroup Kplus (π '' ↑B) (π '' T)) * 2 ^ B_ram.card :=
    Nat.mul_pos Nat.card_pos (by positivity)
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc (Nat.card (New.IdeleRayClassGroup Kplus (π '' ↑B) (π '' T)) * 2 ^ B_ram.card) *
        (Nat.card (M ⧸ normImage (cmConjugation F K) M) *
          (hasseUnitIndex K * NumberField.Units.torsionOrder K) *
          (∏ v ∈ (hT_fin.image π).toFinset, (v.q - 1)))
      = (Nat.card (M ⧸ normImage (cmConjugation F K) M) *
          Nat.card (New.IdeleRayClassGroup Kplus (π '' ↑B) (π '' T))) *
        (2 ^ B_ram.card * (hasseUnitIndex K * NumberField.Units.torsionOrder K) *
          (∏ v ∈ (hT_fin.image π).toFinset, (v.q - 1))) := by ring
    _ = (Nat.card (New.IdeleRayClassGroup K (↑B) T) *
          2 ^ (B.card + Fintype.card (InfinitePlace K) - 1)) *
        (2 ^ B_ram.card * (hasseUnitIndex K * NumberField.Units.torsionOrder K) *
          (∏ v ∈ (hT_fin.image π).toFinset, (v.q - 1))) := by rw [hcone]
    _ = 2 ^ (B.card + Fintype.card (InfinitePlace K) - 1) *
        (Nat.card (New.IdeleRayClassGroup K (↑B) T) * 2 ^ B_ram.card *
          (hasseUnitIndex K * NumberField.Units.torsionOrder K) *
          (∏ v ∈ (hT_fin.image π).toFinset, (v.q - 1))) := by ring
    _ = 2 ^ (B.card + Fintype.card (InfinitePlace K) - 1) *
        (2 * relativeClassNumber K *
          Nat.card (New.IdeleRayClassGroup Kplus (π '' ↑B) (π '' T)) *
          (∏ w ∈ hT_fin.toFinset, (w.q - 1))) := by rw [hratio]
    _ = (2 * 2 ^ (B.card + Fintype.card (InfinitePlace K) - 1)) *
        (Nat.card (New.IdeleRayClassGroup Kplus (π '' ↑B) (π '' T)) *
          relativeClassNumber K * (∏ w ∈ hT_fin.toFinset, (w.q - 1))) := by ring
    _ = (Nat.card (New.IdeleRayClassGroup Kplus (π '' ↑B) (π '' T)) * 2 ^ B_ram.card) *
        (2 ^ (B_inert.card + Module.finrank ℚ Kplus) * relativeClassNumber K *
          (∏ w ∈ hT_fin.toFinset, (w.q - 1))) := by rw [hpow2]; ring

/-- **Unconditional analytic DKSW Lemma 2.12–2.13 cone-order identity directly on `E-RW`'s
canonical `markedFiniteSquare`** (for any abelian CM extension `H / F₀`, any CM-fixed `B ⊆ D`
including `B = ∅` and `B = cmFixedPlaces F₀ D`, and any unramified smoothing set `T_F` disjoint
from `B` with torsion-free smooth units). -/
theorem norm_prod_odd_smoothed_depleted_L_zero_eq_card_markedFiniteSquare
    {F₀ H : Type} [Field F₀] [New.EmbeddedNumberField F₀] [IsTotallyReal F₀]
    [Field H] [New.EmbeddedNumberField H] [IsCMField H]
    [Algebra F₀ H] [IsScalarTower F₀ H New.Ω] [IsGalois F₀ H]
    [Algebra F₀ (maximalRealSubfield H)] [IsScalarTower F₀ (maximalRealSubfield H) H]
    [IsScalarTower F₀ (maximalRealSubfield H) New.Ω] [IsGalois F₀ (maximalRealSubfield H)]
    (U : OpenSubgroup Gal(New.Ω / F₀)) [U.toSubgroup.Normal] [New.IsProGalois U.toSubgroup H New.Ω]
    [IsMulCommutative (Gal(New.Ω / F₀) ⧸ U.toSubgroup)]
    {c : Gal(New.Ω / F₀) ⧸ U.toSubgroup} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (U_plus : OpenSubgroup Gal(New.Ω / F₀)) [U_plus.toSubgroup.Normal]
    [New.IsProGalois U_plus.toSubgroup (maximalRealSubfield H) New.Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    (B_F : Finset (New.FinPlace F₀))
    (hB_F_decomp : ∀ v ∈ B_F,
      c ∈ (New.decompGroup Gal(New.Ω / F₀) (New.placeOver v)).map (QuotientGroup.mk' U.toSubgroup))
    {B D : Finset (New.FinPlace H)}
    (base : D ⊕ (Finset.univ : Finset (InfinitePlace H)))
    (hB_above : ∀ w : New.FinPlace H, w ∈ B ↔ w.below F₀ ∈ B_F)
    (hB_stable : ∀ (g : H ≃ₐ[F₀] H) w, w ∈ B → g • w ∈ B)
    (hBD : B ⊆ D)
    (T_F : Finset (New.FinPlace F₀))
    (hT_unr : ∀ v ∈ T_F, New.inertiaGroup Gal(New.Ω / F₀) (New.placeOver v) ≤ U.toSubgroup)
    (T : Set (New.FinPlace H)) (hT_fin : T.Finite)
    (hT_above : ∀ w : New.FinPlace H, w ∈ T ↔ w.below F₀ ∈ T_F)
    (hT_stable : ∀ (g : H ≃ₐ[F₀] H) w, w ∈ T → g • w ∈ T)
    (hdisj_BT : Disjoint (↑B : Set (New.FinPlace H)) T)
    (hsmooth : ∀ ζ : Hˣ, IsOfFinOrder ζ → ζ ∈ New.smoothUnits H T → ζ = 1) :
    let _ : Finite (Gal(New.Ω / F₀) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(New.Ω / F₀) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
    let allArch : Finset (InfinitePlace H) := Finset.univ
    let hA : ∀ (g : H ≃ₐ[F₀] H) v, v ∈ allArch → g • v ∈ allArch := fun _ _ _ ↦ Finset.mem_univ _
    let M := Nabla (markedFiniteSquare (F := F₀) allArch base T hB_stable hA hT_stable hBD)
    ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F₀) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
        ((∏ v ∈ B_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
         (∏ v ∈ T_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ =
      (Nat.card (M ⧸ normImage (cmConjugation F₀ H) M) : ℝ) := by
  intro hFinG hFintypeHom allArch hA M
  have hB_fix : ∀ w ∈ B, cmConjugation F₀ H • w = w := fun w hw ↦
    (cmConjugation_smul_eq_iff_mem_decomp U hc1 U_plus hU_plus w).2
      (hB_F_decomp _ ((hB_above w).1 hw))
  have hcm_eq : cmFixedPlaces F₀ B = B := Finset.filter_true_of_mem hB_fix
  have hU_above : ∀ w : New.FinPlace H, w ∈ cmFixedPlaces F₀ B ↔ w.below F₀ ∈ B_F := fun w ↦ by
    rw [hcm_eq]; exact hB_above w
  let w₀ : InfinitePlace H := Classical.choice inferInstance
  let i₀ : cmFixedPlaces F₀ B ⊕ allArch := Sum.inr ⟨w₀, Finset.mem_univ w₀⟩
  let z := globalFundamentalCocycle F₀ H
  let p := fun j ↦ localFundamentalCocycle F₀ (orbitPlace (F := F₀) (cmFixedPlaces F₀ B) allArch i₀ j)
  let hcomp := fun j ↦ compatible_localFundamentalCocycle_globalFundamentalCocycle F₀
    (orbitPlace (F := F₀) (cmFixedPlaces F₀ B) allArch i₀ j)
  have hmain := norm_prod_odd_smoothed_depleted_L_zero_eq_card_cm_fixed_cone
    U hc2 hc1 U_plus hU_plus B_F hB_F_decomp B hU_above hB_stable w₀ T_F hT_unr T hT_fin
    hT_above hT_stable hdisj_BT hsmooth z p hcomp
  have halg1 := card_markedFiniteSquare_minus_mul_eq base T hT_fin hB_stable hB_fix hT_stable hBD
    hdisj_BT hsmooth
  have halg2 := card_cm_fixed_cone_mul_eq B hB_stable w₀ T hT_fin hT_stable hdisj_BT hsmooth z p hcomp
  dsimp only at halg1 halg2 hmain
  have hcard_cm :
      ({w ∈ cmFixedPlaces F₀ B | w.asIdeal.ramificationIdx (𝓞 (maximalRealSubfield H)) = 1} :
        Finset (New.FinPlace H)).card =
      ({w ∈ B | w.asIdeal.ramificationIdx (𝓞 (maximalRealSubfield H)) = 1} :
        Finset (New.FinPlace H)).card := by
    rw [hcm_eq]
  rw [hcard_cm] at halg2
  have hpos : 0 < (hasseUnitIndex H * NumberField.Units.torsionOrder H) *
      (∏ v ∈ (hT_fin.image (FinPlace.below (maximalRealSubfield H) (L := H))).toFinset, (v.q - 1)) :=
    Nat.mul_pos (Nat.mul_pos (hasseUnitIndex_pos H) (NumberField.Units.torsionOrder_pos H))
      (Finset.prod_pos fun v _ ↦ Nat.sub_pos_of_lt v.one_lt_q)
  let M₂ := AssembledModule z
    (orbitDecomposition (F := F₀) (cmFixedPlaces F₀ B) allArch i₀) p
    (orbitEmbedding (F := F₀) (cmFixedPlaces F₀ B) allArch i₀) hcomp
    (cmFixedResidualCoefficient B hB_stable T hT_stable)
  have hcard_eq :
      Nat.card (M ⧸ normImage (cmConjugation F₀ H) M) =
        Nat.card (M₂ ⧸ normImage (cmConjugation F₀ H) M₂) := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc _ = Nat.card (M ⧸ normImage (cmConjugation F₀ H) M) *
              (hasseUnitIndex H * NumberField.Units.torsionOrder H) *
              (∏ v ∈ (hT_fin.image (FinPlace.below (maximalRealSubfield H) (L := H))).toFinset, (v.q - 1)) := by ring
      _ = _ := halg1
      _ = _ := halg2.symm
      _ = _ := by ring
  rw [hcard_eq]
  exact hmain

end MarkedFiniteSquareIndex

section LayerMarkedFiniteSquare

open New.OddPart.RitterWeiss New.OddPart.RitterWeiss.Tate

private local instance instMFSThePrime2 : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩

private local instance instMFSBaseAlgebra (b : ℕ) {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω] :
    Algebra (maximalRealSubfield E) (New.OddPart.layerField 2 E b) :=
  layerBaseAlgebra b

private local instance instMFSIsGalois (b : ℕ) {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω] :
    IsGalois (maximalRealSubfield E) (New.OddPart.layerField 2 E b) :=
  isGalois_layer_over_real (ℓ := 2) (E := E) b

private abbrev lmfsUpper {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :=
  let w := markedFinitePlace (F := F) A base h j
  (Rep.ind (MulAction.stabilizer (K ≃ₐ[F] K) w).subtype
    (Rep.of (action (localFundamentalCocycle F w)))).ρ.asModule

private abbrev lmfsLower {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :=
  let w := markedFinitePlace (F := F) A base h j
  (Rep.ind (MulAction.stabilizer (K ≃ₐ[F] K) w).subtype
    (Rep.of (Representation.leftRegular ℤ (MulAction.stabilizer (K ≃ₐ[F] K) w)))).ρ.asModule

private local instance instLMFSUpperAdd {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :
    AddCommGroup (lmfsUpper (F := F) A base h j) := inferInstance

private local instance instLMFSUpperModule {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :
    Module (MonoidAlgebra ℤ (K ≃ₐ[F] K)) (lmfsUpper (F := F) A base h j) := inferInstance

private local instance instLMFSLowerAdd {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :
    AddCommGroup (lmfsLower (F := F) A base h j) := inferInstance

private local instance instLMFSLowerModule {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :
    Module (MonoidAlgebra ℤ (K ≃ₐ[F] K)) (lmfsLower (F := F) A base h j) := inferInstance

/-- **Unconditional `B = ∅` dyadic cyclotomic-layer cone-order identity on `E-RW`'s canonical
`markedFiniteSquare` (ZERO `hS2` assumption — nonvacuous on EVERY physical stage `P.E s`!):**
for EVERY CM field `E`, EVERY depth `b`, EVERY `IsRelSymbol 2 E η`, and EVERY smoothing prime
`prime : FinPlace E⁺` with `η prime ≠ 0` and residue char `> [E⁺ : ℚ] + 1`:
`‖∏_{ψ odd} (1 - χ_ψ(prime) * N prime) * L_{E⁺}(0, ψ)‖ = Nat.card (Nabla (markedFiniteSquare univ i₀ T ∅) ⧸ normImage cAut _)`.
On every physical stage `E = P.E s`, `layer_fixed_dyadic_eq_empty` gives `cmFixedPlaces E⁺ (dyadicPlaces b) = ∅`,
so this IS the exact DKSW Lemma 2.12–2.13 §2.5 cone on `E-RW`'s canonical fundamental classes. -/
theorem norm_prod_odd_smoothed_empty_L_zero_eq_card_layer_markedFiniteSquare
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (b : ℕ) (prime : New.FinPlace (maximalRealSubfield E))
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : New.OddPart.IsRelSymbol 2 E η)
    (hηq : η prime.asIdeal ≠ 0)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ prime.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r) :
    let base := maximalRealSubfield E
    let H := New.OddPart.layerField 2 E b
    let dyadic := dyadicPlaces (E := E) b
    let allArch : Finset (InfinitePlace H) := Finset.univ
    let smoothAt := New.OddPart.layerPlacesAbove 2 E b prime
    let i₀ : dyadic ⊕ allArch := Sum.inr ⟨layerRealPlace (ℓ := 2) (E := E) b, Finset.mem_univ _⟩
    let U := layerPlusSubgroup 2 E b
    let c := layerPlusConj 2 E b
    let _ : Finite (Gal(New.Ω / base) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
    let M := Nabla (markedFiniteSquare (F := base) (B := ∅) (D := dyadic) allArch i₀ smoothAt
      (fun _ _ hv ↦ (Finset.notMem_empty _ hv).elim) (fun _ _ _ ↦ Finset.mem_univ _)
      (layerSmoothing_stable (E := E) b prime) (Finset.empty_subset dyadic))
    let cAut := layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
    ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
        ((1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) prime.asIdeal * (prime.q : ℂ)) *
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ =
      (Nat.card (M ⧸ normImage cAut M) : ℝ) := by
  intro base H dyadic allArch smoothAt i₀ U c hFinG hFintypeHom M cAut
  have := IsScalarTower.of_algebraMap_eq (R := base) (S := H) (A := New.Ω) fun _ ↦ rfl
  have := IsScalarTower.of_algebraMap_eq (R := base) (S := maximalRealSubfield H) (A := H) fun _ ↦ rfl
  have hT_unr : ∀ v ∈ ({prime} : Finset (New.FinPlace base)),
      New.inertiaGroup Gal(New.Ω / base) (New.placeOver v) ≤ U.toSubgroup := fun v hv ↦ by
    rw [Finset.mem_singleton.1 hv]
    exact (layerPlusHom_frob_eq_of_relSymbol hη b (v := prime) hηq).1
  have hT_above : ∀ w : New.FinPlace H, w ∈ smoothAt ↔ w.below base ∈ ({prime} : Finset (New.FinPlace base)) :=
    fun w ↦ by simp only [smoothAt, Finset.mem_singleton]; rfl
  have hsmooth : ∀ ζ : Hˣ, IsOfFinOrder ζ → ζ ∈ New.smoothUnits H smoothAt → ζ = 1 := by
    intro ζ ht hm
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 ht
    exact congrArg Subtype.val (New.OddPart.smoothUnits_torsionFree_above_prime (b := b) hη hηq hchar
      ⟨ζ, hm⟩ n hn (Subtype.ext hpow))
  have hc_eq : cAut = cmConjugation base H := AlgEquiv.ext (New.OddPart.twistAutLayerField_star b)
  have hmain := norm_prod_odd_smoothed_depleted_L_zero_eq_card_markedFiniteSquare
    (F₀ := base) (H := H) U (layerPlusConj_mul_self b) (layerPlusConj_ne_one b)
    (layerPlusMaxRealSubgroup 2 E b) rfl
    ∅ (fun _ hv ↦ (Finset.notMem_empty _ hv).elim) (B := ∅) (D := dyadic) i₀
    (fun _ ↦ by simp) (fun _ _ hv ↦ (Finset.notMem_empty _ hv).elim) (Finset.empty_subset dyadic)
    {prime} hT_unr smoothAt (New.OddPart.finite_layerPlacesAbove b prime) hT_above
    (layerSmoothing_stable (E := E) b prime) (by simp) hsmooth
  have hprod_eq :
      (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ((∏ v ∈ (∅ : Finset (New.FinPlace base)),
              (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
           (∏ v ∈ ({prime} : Finset (New.FinPlace base)),
             (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)) =
      ∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ((1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) prime.asIdeal * (prime.q : ℂ)) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0) :=
    Finset.prod_congr rfl fun ψ _ ↦ by simp
  rw [← hprod_eq, hc_eq]
  exact hmain

private theorem cmFixedPlaces_subset {F K : Type} [Field F] [IsTotallyReal F]
    [Field K] [NumberField K] [IsCMField K] [Algebra F K] (D : Finset (New.FinPlace K)) :
    cmFixedPlaces F D ⊆ D :=
  Finset.filter_subset _ D

/-- **Unconditional `B = cmFixedPlaces` dyadic cyclotomic-layer cone-order identity on `E-RW`'s
canonical `markedFiniteSquare`** (for arbitrary CM fields `E`, coinciding with `B = ∅` on every
physical stage `P.E s` by `layer_fixed_dyadic_eq_empty`). -/
theorem norm_prod_odd_smoothed_fixed_L_zero_eq_card_layer_markedFiniteSquare
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (b : ℕ) (prime : New.FinPlace (maximalRealSubfield E))
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : New.OddPart.IsRelSymbol 2 E η)
    (hηq : η prime.asIdeal ≠ 0)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ prime.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r) :
    let base := maximalRealSubfield E
    let H := New.OddPart.layerField 2 E b
    let dyadic := dyadicPlaces (E := E) b
    let fixed := cmFixedPlaces base dyadic
    let allArch : Finset (InfinitePlace H) := Finset.univ
    let smoothAt := New.OddPart.layerPlacesAbove 2 E b prime
    let i₀ : dyadic ⊕ allArch := Sum.inr ⟨layerRealPlace (ℓ := 2) (E := E) b, Finset.mem_univ _⟩
    let U := layerPlusSubgroup 2 E b
    let c := layerPlusConj 2 E b
    let _ : Finite (Gal(New.Ω / base) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
    let B_F := ((New.placesDividing base 2).toFinite.toFinset).filter fun v ↦
      c ∈ (New.decompGroup Gal(New.Ω / base) (New.placeOver v)).map (QuotientGroup.mk' U.toSubgroup)
    let M := Nabla (markedFiniteSquare (F := base) (B := fixed) (D := dyadic) allArch i₀ smoothAt
      (cmFixedPlaces_stable dyadic (dyadicPlaces_stable (E := E) b))
      (fun _ _ _ ↦ Finset.mem_univ _)
      (layerSmoothing_stable (E := E) b prime) (cmFixedPlaces_subset dyadic))
    let cAut := layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
    ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
        ((∏ v ∈ B_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
         (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) prime.asIdeal * (prime.q : ℂ)) *
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ =
      (Nat.card (M ⧸ normImage cAut M) : ℝ) := by
  intro base H dyadic fixed allArch smoothAt i₀ U c hFinG hFintypeHom B_F M cAut
  have := IsScalarTower.of_algebraMap_eq (R := base) (S := H) (A := New.Ω) fun _ ↦ rfl
  have := IsScalarTower.of_algebraMap_eq (R := base) (S := maximalRealSubfield H) (A := H) fun _ ↦ rfl
  have hq_not2 : (2 : 𝓞 base) ∉ prime.asIdeal := by
    intro h2
    have hbad : Module.finrank ℚ base + 1 < 2 := hchar 2 Nat.prime_two (by simpa using h2)
    have hpos : 0 < Module.finrank ℚ base := Module.finrank_pos
    omega
  have hB_F_decomp : ∀ v ∈ B_F,
      c ∈ (New.decompGroup Gal(New.Ω / base) (New.placeOver v)).map (QuotientGroup.mk' U.toSubgroup) :=
    fun _ hv ↦ (Finset.mem_filter.1 hv).2
  have hfixed_above : ∀ w : New.FinPlace H, w ∈ fixed ↔ w.below base ∈ B_F := by
    intro w
    simp only [fixed, cmFixedPlaces, Finset.mem_filter, B_F, Set.Finite.mem_toFinset]
    have hdyad : w ∈ dyadic ↔ w.below base ∈ New.placesDividing base 2 := by
      have h1 : (w ∈ (dyadic : Set (New.FinPlace H))) ↔ w ∈ New.placesDividing H 2 := by
        rw [dyadicPlaces_coe]
      change w ∈ (dyadic : Set (New.FinPlace H)) ↔ _
      rw [h1]
      change (2 : 𝓞 H) ∈ w.asIdeal ↔ (2 : 𝓞 base) ∈ (w.below base).asIdeal
      change (2 : 𝓞 H) ∈ w.asIdeal ↔ algebraMap (𝓞 base) (𝓞 H) (2 : 𝓞 base) ∈ w.asIdeal
      rw [map_ofNat]
    rw [hdyad, cmConjugation_smul_eq_iff_mem_decomp U (layerPlusConj_ne_one b)
      (layerPlusMaxRealSubgroup 2 E b) rfl w]
  have hT_unr : ∀ v ∈ ({prime} : Finset (New.FinPlace base)),
      New.inertiaGroup Gal(New.Ω / base) (New.placeOver v) ≤ U.toSubgroup := fun v hv ↦ by
    rw [Finset.mem_singleton.1 hv]
    exact (layerPlusHom_frob_eq_of_relSymbol hη b (v := prime) hηq).1
  have hdisj : Disjoint (↑fixed : Set (New.FinPlace H)) smoothAt := by
    refine Disjoint.mono_left (fun w hw ↦ (Finset.mem_filter.1 hw).1) ?_
    rw [dyadicPlaces_coe]
    exact New.OddPart.disjoint_placesDividing_layerPlacesAbove hq_not2
  have hT_above : ∀ w : New.FinPlace H, w ∈ smoothAt ↔ w.below base ∈ ({prime} : Finset (New.FinPlace base)) :=
    fun w ↦ by simp only [smoothAt, Finset.mem_singleton]; rfl
  have hsmooth : ∀ ζ : Hˣ, IsOfFinOrder ζ → ζ ∈ New.smoothUnits H smoothAt → ζ = 1 := by
    intro ζ ht hm
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 ht
    exact congrArg Subtype.val (New.OddPart.smoothUnits_torsionFree_above_prime (b := b) hη hηq hchar
      ⟨ζ, hm⟩ n hn (Subtype.ext hpow))
  have hc_eq : cAut = cmConjugation base H := AlgEquiv.ext (New.OddPart.twistAutLayerField_star b)
  have hmain := norm_prod_odd_smoothed_depleted_L_zero_eq_card_markedFiniteSquare
    (F₀ := base) (H := H) U (layerPlusConj_mul_self b) (layerPlusConj_ne_one b)
    (layerPlusMaxRealSubgroup 2 E b) rfl
    B_F hB_F_decomp (B := fixed) (D := dyadic) i₀ hfixed_above
    (cmFixedPlaces_stable dyadic (dyadicPlaces_stable (E := E) b))
    (cmFixedPlaces_subset dyadic)
    {prime} hT_unr smoothAt (New.OddPart.finite_layerPlacesAbove b prime) hT_above
    (layerSmoothing_stable (E := E) b prime) hdisj hsmooth
  have hprod_sing :
      (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ((∏ v ∈ B_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
           (∏ v ∈ ({prime} : Finset (New.FinPlace base)),
             (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)) =
      ∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ((∏ v ∈ B_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
           (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) prime.asIdeal * (prime.q : ℂ)) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0) :=
    Finset.prod_congr rfl fun ψ _ ↦ by simp
  rw [← hprod_sing, hc_eq]
  exact hmain

private lemma smoothUnits_abelianQuotSubfield_torsionFree
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (b : ℕ) (prime : New.FinPlace (maximalRealSubfield E))
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : New.OddPart.IsRelSymbol 2 E η)
    (hηq : η prime.asIdeal ≠ 0)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ prime.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)
    (K : Subgroup (Gal(New.Ω / maximalRealSubfield E) ⧸ (layerPlusSubgroup 2 E b).toSubgroup))
    [NumberField (New.abelianQuotSubfield (layerPlusSubgroup 2 E b) K)] :
    let base := maximalRealSubfield E
    let HK := New.abelianQuotSubfield (layerPlusSubgroup 2 E b) K
    ∀ ζ : HKˣ, IsOfFinOrder ζ → ζ ∈ New.smoothUnits HK {w : New.FinPlace HK | w.below base = prime} →
      ζ = 1 := by
  intro base HK ζ hζ_fin hζ_sm
  have := IsScalarTower.of_algebraMap_eq (R := base) (S := New.OddPart.layerField 2 E b) (A := New.Ω) fun _ ↦ rfl
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hζ_fin
  have hζ_pow_val : (ζ : HK) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]
  have hζ_int : IsIntegral ℤ (ζ : HK) :=
    ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C _ hn.ne', by
      simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, hζ_pow_val]⟩
  have hζ_inv_int : IsIntegral ℤ ((ζ⁻¹ : HKˣ) : HK) :=
    ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C _ hn.ne', by
      simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, hζ_pow_val]⟩
  let u : (𝓞 HK)ˣ :=
    { val := ⟨(ζ : HK), hζ_int⟩
      inv := ⟨((ζ⁻¹ : HKˣ) : HK), hζ_inv_int⟩
      val_inv := Subtype.ext ζ.mul_inv
      inv_val := Subtype.ext ζ.inv_mul }
  let φ : HK →ₐ[base] New.OddPart.layerField 2 E b :=
    New.abelianQuotSubfieldToH (H := New.OddPart.layerField 2 E b) (layerPlusSubgroup 2 E b) K
  let f : 𝓞 HK →+* 𝓞 (New.OddPart.layerField 2 E b) := RingOfIntegers.mapRingHom φ.toRingHom
  let uH : (𝓞 (New.OddPart.layerField 2 E b))ˣ := Units.map f.toMonoidHom u
  have hu_pow : u ^ n = 1 := by
    apply Units.ext; apply Subtype.ext
    change (ζ : HK) ^ n = 1
    exact hζ_pow_val
  have huH_fin : IsOfFinOrder uH := by
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩
    change (Units.map f.toMonoidHom u) ^ n = 1
    rw [← map_pow, hu_pow, map_one]
  have huH_sm : uH ∈ smoothIntUnits (New.OddPart.layerField 2 E b)
      (New.OddPart.layerPlacesAbove 2 E b prime) := by
    intro w hw
    have hwK : (w.comap φ.toRingHom).below base = prime := by
      have hbel : (w.comap φ.toRingHom).below base = w.below base :=
        HeightOneSpectrum.ext (by
          ext x
          change RingOfIntegers.mapRingHom φ.toRingHom
              (RingOfIntegers.mapRingHom (algebraMap base HK) x) ∈ w.asIdeal ↔
            RingOfIntegers.mapRingHom (algebraMap base (New.OddPart.layerField 2 E b)) x ∈ w.asIdeal
          have hx : RingOfIntegers.mapRingHom φ.toRingHom
              (RingOfIntegers.mapRingHom (algebraMap base HK) x) =
              RingOfIntegers.mapRingHom (algebraMap base (New.OddPart.layerField 2 E b)) x :=
            Subtype.ext (φ.commutes x.1)
          rw [hx])
      rw [hbel]
      exact hw
    have hmem : (u : 𝓞 HK) - 1 ∈ (w.comap φ.toRingHom).asIdeal :=
      ((w.comap φ.toRingHom).valuation_lt_one_iff_mem ((u : 𝓞 HK) - 1)).1 (hζ_sm (w.comap φ.toRingHom) hwK)
    have h1 : f ((u : 𝓞 HK) - 1) ∈ w.asIdeal := hmem
    rwa [map_sub, map_one] at h1
  have huH_one : uH = 1 :=
    smoothIntUnits_layerField_torsionFree b hη hηq hchar uH huH_sm huH_fin
  apply Units.ext
  apply φ.injective
  have h1 := congrArg (fun x : (𝓞 (New.OddPart.layerField 2 E b))ˣ ↦ (x.1 : New.OddPart.layerField 2 E b)) huH_one
  exact h1.trans (map_one φ).symm

private lemma finPlace_below_smul_eq
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (g : K ≃ₐ[F] K) (w : New.FinPlace K) :
    (g • w).below F = w.below F := by
  have hcomap : GroundTheory.Global.AdeleBaseChange.comapPrime g.toRingEquiv (g • w) = w := by
    rw [GroundTheory.Global.AdeleBaseChange.comapPrime_eq_inv_smul, inv_smul_smul]
  conv_rhs => rw [← hcomap]
  apply HeightOneSpectrum.ext; ext x
  change algebraMap (𝓞 F) (𝓞 K) x ∈ (g • w).asIdeal ↔
    RingOfIntegers.mapRingHom (g : K →+* K) (algebraMap (𝓞 F) (𝓞 K) x) ∈ (g • w).asIdeal
  have hfix : RingOfIntegers.mapRingHom (g : K →+* K) (algebraMap (𝓞 F) (𝓞 K) x) =
      algebraMap (𝓞 F) (𝓞 K) x :=
    RingOfIntegers.coe_injective (g.commutes (x : F))
  rw [hfix]

/-- **Abelian CM subfield `H_K = abelianQuotSubfield U K` (`c ∉ K`) `B = ∅` cone-order identity
on `E-RW`'s canonical `markedFiniteSquare`** (DKSW §2.5 Lemmas 2.11–2.13, ZERO `hS2` assumption):
for EVERY subgroup `K ≤ Gal(Ω / E⁺) ⧸ layerPlusSubgroup 2 E b` with `c ∉ K`, the product of
`q`-smoothed `L(0, ψ)` over all odd characters `ψ` factoring through `H_K` (`K ≤ ker ψ`) has
complex norm EQUAL to `Nat.card (Nabla (markedFiniteSquare (K := H_K) ... ∅) ⧸ normImage c _)`. -/
theorem norm_prod_odd_smoothed_empty_L_zero_eq_card_subfield_markedFiniteSquare
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (b : ℕ) (prime : New.FinPlace (maximalRealSubfield E))
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : New.OddPart.IsRelSymbol 2 E η)
    (hηq : η prime.asIdeal ≠ 0)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ prime.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)
    (K : Subgroup (Gal(New.Ω / maximalRealSubfield E) ⧸ (layerPlusSubgroup 2 E b).toSubgroup))
    (hcK : layerPlusConj 2 E b ∉ K) :
    let base := maximalRealSubfield E
    let U := layerPlusSubgroup 2 E b
    let c := layerPlusConj 2 E b
    let HK := New.abelianQuotSubfield U K
    let _ : @IsScalarTower base (New.OddPart.layerField 2 E b) New.Ω
        Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let _ : @IsScalarTower base (maximalRealSubfield (New.OddPart.layerField 2 E b))
        (New.OddPart.layerField 2 E b) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let _ : NumberField HK := New.numberField_abelianQuotSubfield (H := New.OddPart.layerField 2 E b) U K
    let _ : IsCMField HK := New.isCMField_abelianQuotSubfield (H := New.OddPart.layerField 2 E b)
      U c (layerPlusMaxRealSubgroup 2 E b) rfl K (layerPlusConj_ne_one b) hcK
    let allArch : Finset (InfinitePlace HK) := Finset.univ
    let T_K : Set (New.FinPlace HK) := {w : New.FinPlace HK | w.below base = prime}
    let _ : Finite (Gal(New.Ω / base) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
    ∀ (basePt : (∅ : Finset (New.FinPlace HK)) ⊕ allArch),
      let M := Nabla (markedFiniteSquare (F := base) (B := ∅) (D := ∅) allArch basePt T_K
        (fun _ _ hv ↦ (Finset.notMem_empty _ hv).elim) (fun _ _ _ ↦ Finset.mem_univ _)
        (fun g w hw ↦ (finPlace_below_smul_eq g w).trans hw) (Finset.Subset.refl ∅))
      ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦
            ψ c ≠ 1 ∧ K ≤ ψ.ker),
          ((1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) prime.asIdeal * (prime.q : ℂ)) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ =
        (Nat.card (M ⧸ normImage (cmConjugation base HK) M) : ℝ) := by
  intro base U c HK hSTΩ hSTmr hNFK hCMK allArch T_K hFinG hFintypeHom basePt M
  have hT_K_fin : T_K.Finite := by
    have hpre : T_K = FinPlace.comap (algebraMap base HK) ⁻¹' ({prime} : Set (New.FinPlace base)) := rfl
    rw [hpre]
    simpa [Set.preimage_compl] using
      New.tendsto_place_comap_cofinite (algebraMap base HK)
        (Set.finite_singleton prime).compl_mem_cofinite
  have hT_unr : ∀ v ∈ ({prime} : Finset (New.FinPlace base)),
      New.inertiaGroup Gal(New.Ω / base) (New.placeOver v) ≤ U.toSubgroup := fun v hv ↦ by
    rw [Finset.mem_singleton.1 hv]
    exact (layerPlusHom_frob_eq_of_relSymbol hη b (v := prime) hηq).1
  let : Algebra base (maximalRealSubfield HK) :=
    New.algebra_F_maxReal_abelianQuotSubfield (H := New.OddPart.layerField 2 E b) U K
  let : IsScalarTower base (maximalRealSubfield HK) HK :=
    New.isScalarTower_F_maxReal_abelianQuotSubfield (H := New.OddPart.layerField 2 E b) U K
  let π := FinPlace.below (maximalRealSubfield HK) (L := HK)
  let T_HK : Finset (New.FinPlace HK) := hT_K_fin.toFinset
  let T_HKp : Finset (New.FinPlace (maximalRealSubfield HK)) := (hT_K_fin.image π).toFinset
  have hT_HK : ∀ w : New.FinPlace HK, w ∈ T_HK ↔ w.below base ∈ ({prime} : Finset (New.FinPlace base)) :=
    fun w ↦ by simp [T_HK, T_K]
  have hT_HKp : ∀ u : New.FinPlace (maximalRealSubfield HK),
      u ∈ T_HKp ↔ u.below base ∈ ({prime} : Finset (New.FinPlace base)) := fun u ↦ by
    simp only [T_HKp, Set.Finite.mem_toFinset, Set.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hbel : (π w).below base = w.below base := by
        apply HeightOneSpectrum.ext; ext x
        change RingOfIntegers.mapRingHom (algebraMap (maximalRealSubfield HK) HK)
            (RingOfIntegers.mapRingHom (algebraMap base (maximalRealSubfield HK)) x) ∈ w.asIdeal ↔ _
        have hx : RingOfIntegers.mapRingHom (algebraMap (maximalRealSubfield HK) HK)
            (RingOfIntegers.mapRingHom (algebraMap base (maximalRealSubfield HK)) x) =
            RingOfIntegers.mapRingHom (algebraMap base HK) x :=
          Subtype.ext (IsScalarTower.algebraMap_apply base (maximalRealSubfield HK) HK x.1).symm
        rw [hx]; rfl
      rw [hbel]; exact hw
    · intro hu
      obtain ⟨w, hw⟩ := FinPlace.comap_surjective (algebraMap (maximalRealSubfield HK) HK) u
      refine ⟨w, ?_, hw⟩
      have hbel : w.below base = u.below base := by
        rw [← hw]
        apply HeightOneSpectrum.ext; ext x
        change RingOfIntegers.mapRingHom (algebraMap base HK) x ∈ w.asIdeal ↔
          RingOfIntegers.mapRingHom (algebraMap (maximalRealSubfield HK) HK)
            (RingOfIntegers.mapRingHom (algebraMap base (maximalRealSubfield HK)) x) ∈ w.asIdeal
        have hx : RingOfIntegers.mapRingHom (algebraMap (maximalRealSubfield HK) HK)
            (RingOfIntegers.mapRingHom (algebraMap base (maximalRealSubfield HK)) x) =
            RingOfIntegers.mapRingHom (algebraMap base HK) x :=
          Subtype.ext (IsScalarTower.algebraMap_apply base (maximalRealSubfield HK) HK x.1).symm
        rw [hx]
      exact hbel.trans hu
  have hana := norm_prod_odd_ker_ge_smoothed_artinHeckeL_zero_mul_eq
    (F := base) (H := New.OddPart.layerField 2 E b) U (layerPlusConj_mul_self b)
    (layerPlusConj_ne_one b) (layerPlusMaxRealSubgroup 2 E b) rfl K hcK
    {prime} hT_unr T_HK hT_HK T_HKp hT_HKp
  have hprod_sing :
      (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦
            ψ c ≠ 1 ∧ K ≤ ψ.ker),
          ((∏ v ∈ ({prime} : Finset (New.FinPlace base)),
              (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)) =
      ∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦
            ψ c ≠ 1 ∧ K ≤ ψ.ker),
          ((1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) prime.asIdeal * (prime.q : ℂ)) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0) :=
    Finset.prod_congr rfl fun ψ _ ↦ by simp
  rw [hprod_sing] at hana
  set cM : ℕ := Nat.card (M ⧸ normImage (cmConjugation base HK) M)
  have halg : cM * (hasseUnitIndex HK * NumberField.Units.torsionOrder HK) *
        (∏ u ∈ T_HKp, (u.q - 1)) =
      2 ^ (({w ∈ (∅ : Finset (New.FinPlace HK)) |
          w.asIdeal.ramificationIdx (𝓞 (maximalRealSubfield HK)) = 1}).card +
          Module.finrank ℚ (maximalRealSubfield HK)) *
        relativeClassNumber HK * (∏ w ∈ T_HK, (w.q - 1)) :=
    card_markedFiniteSquare_minus_mul_eq (F := base) (K := HK) (B := ∅) (D := ∅)
      basePt T_K hT_K_fin (fun _ _ hv ↦ (Finset.notMem_empty _ hv).elim)
      (fun _ hv ↦ (Finset.notMem_empty _ hv).elim)
      (fun g w hw ↦ (finPlace_below_smul_eq g w).trans hw) (Finset.Subset.refl ∅) (by simp)
      (smoothUnits_abelianQuotSubfield_torsionFree b prime hη hηq hchar K)
  have hzero : ({w ∈ (∅ : Finset (New.FinPlace HK)) |
        w.asIdeal.ramificationIdx (𝓞 (maximalRealSubfield HK)) = 1}).card +
        Module.finrank ℚ (maximalRealSubfield HK) =
      Module.finrank ℚ (maximalRealSubfield HK) := by simp
  rw [hzero] at halg
  have halg_R :
      (cM : ℝ) *
        ((hasseUnitIndex HK : ℝ) * (NumberField.Units.torsionOrder HK : ℝ) *
          ∏ u ∈ T_HKp, ((u.q - 1 : ℕ) : ℝ)) =
      (2 : ℝ) ^ Module.finrank ℚ (maximalRealSubfield HK) * (relativeClassNumber HK : ℝ) *
        (∏ w ∈ T_HK, ((w.q - 1 : ℕ) : ℝ)) := by
    have hcast : ((cM * (hasseUnitIndex HK * NumberField.Units.torsionOrder HK) *
          ∏ u ∈ T_HKp, (u.q - 1) : ℕ) : ℝ) =
        ((2 ^ Module.finrank ℚ (maximalRealSubfield HK) * relativeClassNumber HK *
          ∏ w ∈ T_HK, (w.q - 1) : ℕ) : ℝ) := by exact_mod_cast halg
    push_cast at hcast
    linarith
  have hden_pos : (0 : ℝ) < (hasseUnitIndex HK : ℝ) * (NumberField.Units.torsionOrder HK : ℝ) *
      ∏ u ∈ T_HKp, ((u.q - 1 : ℕ) : ℝ) :=
    mul_pos (mul_pos (Nat.cast_pos.2 (hasseUnitIndex_pos HK))
      (Nat.cast_pos.2 (NumberField.Units.torsionOrder_pos HK)))
      (Finset.prod_pos fun u _ ↦ Nat.cast_pos.2 (Nat.sub_pos_of_lt u.one_lt_q))
  exact mul_right_cancel₀ hden_pos.ne' (hana.trans halg_R.symm)

end LayerMarkedFiniteSquare

end New.BrumerStark
