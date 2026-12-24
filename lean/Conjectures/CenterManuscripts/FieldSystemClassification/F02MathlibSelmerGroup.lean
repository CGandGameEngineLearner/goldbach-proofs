import Mathlib
import Conjectures.CenterManuscripts.FieldSystemClassification.F00MathlibBasic
import Conjectures.CenterManuscripts.FieldMordellWeil.MathlibFractionalIdeal
import Conjectures.CenterManuscripts.FieldSystemClassification.F01MathlibSIntegers

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the Goldbach community module at
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/57fdf6320bb86ad60f11aeaa27f0b838432827a4/lean/Conjectures/CenterManuscripts/FieldMordellWeil/MathlibSelmerGroup.lean
Adjusted imports for the existing height-one valuation lemma in the
Merel library. The high genus argument uses lsernau/abc-lean at commit
6b1a33c1a32933e35fb9584b09ac00f74f4eea16, Copyright 2026 Anthropic, PBC.
See the root file for the license and full notices.
-/
/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
/- Adapted from https://github.com/MichaelStollBayreuth/EllipticCurves
Revision 2164fb57f067b75cd515029cddb2be50fd059983
Source EllipticCurves/Mathlib/SelmerGroup.lean
Changes: reorganized imports and namespaces, expanded local abbreviations,
omitted unused generated declarations and adjusted proofs for this project.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
-/

section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum FractionalIdeal

open scoped nonZeroDivisors

theorem Group.fg_of_module_finite_int {G : Type*} [CommGroup G]
    (h : Module.Finite ℤ (Additive G)) : IsMulFG G :=
  isAddFG_additive_iff.mp (Module.Finite.iff_addGroup_fg.mp h)

theorem Subgroup.fg_of_commGroup_fg {G : Type*} [CommGroup G] [IsMulFG G] (H : Subgroup G) :
    IsMulFG H :=
  Group.fg_of_module_finite_int <| Module.Finite.iff_fg.mpr <|
    IsNoetherian.noetherian (R := ℤ) (AddSubgroup.toIntSubmodule H.toAddSubgroup)

theorem Group.fg_of_fg_ker_of_fg_range {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (hker : IsMulFG φ.ker) (hrange : IsMulFG φ.range) : IsMulFG G := by
  obtain ⟨S, hS, hSfin⟩ := (Subgroup.fg_iff _).mp ((Group.fg_iff_subgroup_fg _).mp hker)
  obtain ⟨T, hT, hTfin⟩ := (Subgroup.fg_iff _).mp ((Group.fg_iff_subgroup_fg _).mp hrange)

  obtain ⟨V, -, hVfin, hTV⟩ := (Set.exists_subset_image_finite_and (s := Set.univ)).mp
    ⟨T, fun t ht ↦ by simpa using hT.le (Subgroup.subset_closure ht), hTfin, subset_rfl⟩
  refine Group.fg_iff.mpr ⟨V ∪ S, ?_, hVfin.union hSfin⟩
  refine Subgroup.map_injective_of_ker_le φ
    (hS.ge.trans (Subgroup.closure_mono Set.subset_union_right)) le_top
    (le_antisymm (Subgroup.map_mono le_top) ?_)
  rw [← MonoidHom.range_eq_map, ← hT, MonoidHom.map_closure, Set.image_union]
  exact Subgroup.closure_mono (hTV.trans Set.subset_union_left)

theorem Subgroup.two_mul_card_inf_ker_le {G H : Type*} [Group G] [Group H] {X : Subgroup G}
    [Finite X] (φ : G →* H) {x : G} (hx : x ∈ X) (hφx : φ x ≠ 1) :
    2 * Nat.card (X ⊓ φ.ker : Subgroup G) ≤ Nat.card X := by
  set ψ := φ.comp X.subtype with hψ
  have : Finite ψ.range := Finite.of_surjective _ ψ.rangeRestrict_surjective
  have hker : Nat.card ψ.ker = Nat.card (X ⊓ φ.ker : Subgroup G) :=
    Nat.card_congr ⟨fun a ↦ ⟨a.1, a.1.2, a.2⟩, fun a ↦ ⟨⟨a.1, a.2.1⟩, a.2.2⟩,
      fun a ↦ rfl, fun a ↦ rfl⟩
  have hrange : 2 ≤ Nat.card ψ.range := by
    have : Nontrivial ψ.range :=
      ⟨1, ⟨ψ ⟨x, hx⟩, MonoidHom.mem_range.mpr ⟨⟨x, hx⟩, rfl⟩⟩,
        fun hc ↦ hφx (Subtype.ext_iff.mp hc).symm⟩
    exact Finite.one_lt_card
  calc 2 * Nat.card (X ⊓ φ.ker : Subgroup G) = 2 * Nat.card ψ.ker := by rw [hker]
    _ ≤ Nat.card ψ.range * Nat.card ψ.ker := Nat.mul_le_mul_right _ hrange
    _ = Nat.card X := by rw [mul_comm]; exact Subgroup.card_ker_mul_card_range ψ

lemma AddMonoidHom.ker_nsmulAddMonoidHom {G : Type*} [AddCommGroup G] [HasUniqueDiv G] {n : ℕ}
    (hn : n ≠ 0) : (nsmulAddMonoidHom (α := G) n).ker = ⊥ :=
  AddMonoidHom.ker_eq_bot _ fun _ _ hab ↦
    nsmul_right_injective hn (by simpa only [nsmulAddMonoidHom_apply] using hab)

lemma AddMonoidHom.range_nsmulAddMonoidHom (R : Type*) [CommRing R] (n : ℕ) :
    (nsmulAddMonoidHom (α := R) n).range = (Ideal.span {(n : R)}).toAddSubgroup := by
  ext x
  simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, Submodule.mem_toAddSubgroup,
    Ideal.mem_span_singleton']
  constructor <;> exact fun ⟨c, hc⟩ ↦ ⟨c, by rw [← hc, nsmul_eq_mul, mul_comm]⟩

open AddSubgroup in

private lemma relIndex_range_comp_subtype {G : Type*} [AddCommGroup G]
    (U : AddSubgroup G) (n : ℕ) :
    (((nsmulAddMonoidHom (α := G) n).comp U.subtype).range).relIndex
        (nsmulAddMonoidHom (α := G) n).range =
      ((nsmulAddMonoidHom (α := G) n).ker ⊔ U).index := by
  set φG := nsmulAddMonoidHom (α := G) n
  set B : AddSubgroup G := (φG.comp U.subtype).range
  set C : AddSubgroup G := φG.ker ⊔ U
  set ρ := (QuotientAddGroup.mk' (B.addSubgroupOf φG.range)).comp φG.rangeRestrict with hρdef
  have hρ : Function.Surjective ρ :=
    (QuotientAddGroup.mk'_surjective _).comp φG.rangeRestrict_surjective
  have hker : ρ.ker = C := by
    ext g
    rw [AddMonoidHom.mem_ker, hρdef, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff]
    constructor
    · intro ⟨u, hu⟩
      refine AddSubgroup.mem_sup.mpr ⟨g - u, ?_, u, u.2, by abel⟩
      rw [AddMonoidHom.mem_ker, map_sub]
      have : φG (u : G) = φG g := hu
      rw [this, sub_self]
    · intro hg
      obtain ⟨k, hk, u, hu, rfl⟩ := AddSubgroup.mem_sup.mp hg
      refine ⟨⟨u, hu⟩, ?_⟩
      have hk0 : φG k = 0 := hk
      show φG (u : G) = φG (k + u)
      rw [map_add, hk0, zero_add]
  calc B.relIndex φG.range
      = Nat.card (φG.range ⧸ B.addSubgroupOf φG.range) := rfl
    _ = Nat.card (G ⧸ C) := Nat.card_congr <| ((QuotientAddGroup.quotientKerEquivOfSurjective
          ρ hρ).symm.trans (QuotientAddGroup.quotientAddEquivOfEq hker)).toEquiv
    _ = C.index := rfl

open AddSubgroup in

private lemma relIndex_sup_ker_mul_card_ker {G : Type*} [AddCommGroup G]
    (U : AddSubgroup G) (n : ℕ) :
    U.relIndex ((nsmulAddMonoidHom (α := G) n).ker ⊔ U) *
        Nat.card (nsmulAddMonoidHom (α := U) n).ker =
      Nat.card (nsmulAddMonoidHom (α := G) n).ker := by
  set φG := nsmulAddMonoidHom (α := G) n
  set φU := nsmulAddMonoidHom (α := U) n
  have h2 : Nat.card (φG.ker ⧸ U.addSubgroupOf φG.ker) = U.relIndex (φG.ker ⊔ U) :=
    Nat.card_congr (QuotientAddGroup.quotientInfEquivSumNormalQuotient φG.ker U).toEquiv
  have h3 : Nat.card (U.addSubgroupOf φG.ker) = Nat.card φU.ker :=
    Nat.card_congr
      ⟨fun x ↦ ⟨⟨(x : G), x.2⟩, Subtype.ext (x : φG.ker).2⟩,
        fun y ↦ ⟨⟨(y : U), congrArg Subtype.val y.2⟩, (y : U).2⟩,
        fun x ↦ rfl, fun y ↦ rfl⟩
  rw [← h2, ← h3]
  exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup _).symm

open AddSubgroup in

theorem AddSubgroup.index_range_nsmul_mul_card_ker {G : Type*} [AddCommGroup G]
    (U : AddSubgroup G) [U.FiniteIndex] (n : ℕ) :
    (nsmulAddMonoidHom (α := G) n).range.index *
        Nat.card ((nsmulAddMonoidHom (α := U) n)).ker =
      Nat.card ((nsmulAddMonoidHom (α := G) n)).ker *
        (nsmulAddMonoidHom (α := U) n).range.index := by
  set φG := nsmulAddMonoidHom (α := G) n
  set φU := nsmulAddMonoidHom (α := U) n
  set B : AddSubgroup G := (φG.comp U.subtype).range
  set C : AddSubgroup G := φG.ker ⊔ U

  have hBA : B ≤ φG.range := by
    rintro _ ⟨u, rfl⟩
    exact ⟨u, rfl⟩
  have hBU : B ≤ U := by
    rintro _ ⟨u, rfl⟩
    exact U.nsmul_mem u.2 n
  have hUC : U ≤ C := le_sup_right

  have hrBU : B.relIndex U = φU.range.index := by
    have h : B.addSubgroupOf U = φU.range := by
      ext u
      exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, Subtype.ext hw⟩, fun ⟨w, hw⟩ ↦ ⟨w, congrArg Subtype.val hw⟩⟩
    rw [relIndex, h]
  have hrBA : B.relIndex φG.range = C.index := relIndex_range_comp_subtype U n
  have hUK : U.relIndex C * Nat.card φU.ker = Nat.card φG.ker :=
    relIndex_sup_ker_mul_card_ker U n

  have h24 : C.index * φG.range.index = φU.range.index * U.index := by
    rw [← hrBA, ← hrBU, relIndex_mul_index hBA, relIndex_mul_index hBU]
  have hCne : C.index ≠ 0 := by
    intro h
    exact FiniteIndex.index_ne_zero (H := U)
      (Nat.eq_zero_of_zero_dvd (h ▸ AddSubgroup.index_dvd_of_le hUC))
  have hA : φG.range.index = φU.range.index * U.relIndex C := by
    refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hCne) ?_
    rw [h24, ← relIndex_mul_index hUC]
    ring
  calc φG.range.index * Nat.card φU.ker
      = φU.range.index * (U.relIndex C * Nat.card φU.ker) := by rw [hA]; ring
    _ = φU.range.index * Nat.card φG.ker := by rw [hUK]
    _ = Nat.card φG.ker * φU.range.index := mul_comm _ _

lemma AddEquiv.map_ker_nsmulAddMonoidHom {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃+ N) (n : ℕ) :
    ((nsmulAddMonoidHom (α := M) n).ker).map e.toAddMonoidHom =
      (nsmulAddMonoidHom (α := N) n).ker := by
  ext x
  rw [AddSubgroup.mem_map_equiv]
  simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
  rw [← map_nsmul, EmbeddingLike.map_eq_zero_iff]

lemma AddEquiv.index_range_nsmulAddMonoidHom {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃+ N) (n : ℕ) :
    (nsmulAddMonoidHom (α := M) n).range.index = (nsmulAddMonoidHom (α := N) n).range.index := by
  simpa [AddEquiv.map_range_nsmulAddMonoidHom]
    using (AddSubgroup.index_map_equiv (nsmulAddMonoidHom (α := M) n).range e).symm

lemma nsmulAddMonoidHom_range_prod (A B : Type*) [AddCommGroup A] [AddCommGroup B] (n : ℕ) :
    (nsmulAddMonoidHom (α := A × B) n).range =
      ((nsmulAddMonoidHom (α := A) n).range).prod (nsmulAddMonoidHom (α := B) n).range := by
  ext x
  simp only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, AddSubgroup.mem_prod]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y.1, congrArg Prod.fst hy⟩, ⟨y.2, congrArg Prod.snd hy⟩⟩,
    fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨(a, b), Prod.ext ha hb⟩⟩

lemma nsmulAddMonoidHom_ker_prod (A B : Type*) [AddCommGroup A] [AddCommGroup B] (n : ℕ) :
    (nsmulAddMonoidHom (α := A × B) n).ker =
      ((nsmulAddMonoidHom (α := A) n).ker).prod (nsmulAddMonoidHom (α := B) n).ker := by
  ext x
  simp [AddMonoidHom.mem_ker, AddSubgroup.mem_prod, Prod.ext_iff]

lemma Module.rank_eq_zero_of_finite (R M : Type*) [Ring R] [CharZero R] [AddCommGroup M]
    [Module R M] [Finite M] :
    Module.rank R M = 0 :=
  rank_eq_zero_iff.mpr fun x ↦ ⟨addOrderOf x, Nat.cast_ne_zero.mpr (addOrderOf_pos x).ne',
    by rw [Nat.cast_smul_eq_nsmul]; exact addOrderOf_nsmul_eq_zero x⟩

open scoped DirectSum in
open Module in

theorem AddSubgroup.index_range_nsmul_of_fg (G : Type*) [AddCommGroup G] [IsAddFG G]
    {n : ℕ} (hn : n ≠ 0) :
    (nsmulAddMonoidHom (α := G) n).range.index =
      n ^ finrank ℤ G * Nat.card (nsmulAddMonoidHom (α := G) n).ker := by
  obtain ⟨r, ι, fι, p, hp, e, ⟨eqv⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  have hne (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).pos.ne'⟩
  have hTfin : Finite (⨁ i, ZMod (p i ^ e i)) := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  have hidx : (nsmulAddMonoidHom (α := G) n).range.index
      = (nsmulAddMonoidHom (α := (Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) n).range.index := by
    simpa [AddEquiv.map_range_nsmulAddMonoidHom]
      using (AddSubgroup.index_map_equiv (nsmulAddMonoidHom (α := G) n).range eqv).symm
  have hker : Nat.card (nsmulAddMonoidHom (α := G) n).ker
      = Nat.card (nsmulAddMonoidHom (α := (Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) n).ker := by
    rw [← eqv.map_ker_nsmulAddMonoidHom n]
    exact Nat.card_congr
      (AddSubgroup.equivMapOfInjective _ eqv.toAddMonoidHom eqv.injective).toEquiv
  have hrk : finrank ℤ G = r := by
    have h1 : Module.rank ℤ ((Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) = r := by
      set π := LinearMap.fst ℤ (Fin r →₀ ℤ) (⨁ i, ZMod (p i ^ e i)) with hπ
      have h0 : Module.rank ℤ (LinearMap.ker π) = 0 := by
        have e2 : LinearMap.ker π ≃ₗ[ℤ] ⨁ i, ZMod (p i ^ e i) :=
          { toFun x := x.1.2
            map_add' _ _ := rfl
            map_smul' _ _ := rfl
            invFun t := ⟨(0, t), rfl⟩
            left_inv x := Subtype.ext (Prod.ext (x.2 : x.1.1 = 0).symm rfl)
            right_inv t := rfl }
        rw [e2.rank_eq]
        exact Module.rank_eq_zero_of_finite ℤ _
      rw [← π.rank_range_add_rank_ker, LinearMap.range_eq_top.mpr Prod.fst_surjective, rank_top,
        rank_finsupp_self', Cardinal.mk_fin, h0, add_zero]
    have h2 : finrank ℤ ((Fin r →₀ ℤ) × ⨁ i, ZMod (p i ^ e i)) = r := by
      simp [Module.finrank, h1]
    rw [eqv.toIntLinearEquiv.finrank_eq]
    convert h2 using 2
  have hkerF : (nsmulAddMonoidHom (α := Fin r →₀ ℤ) n).ker = ⊥ :=
    (AddMonoidHom.ker_eq_bot_iff _).mpr
      (AddSubgroup.nsmulAddMonoidHom_injective_of_isTorsionFree hn)
  rw [hidx, hker, hrk, nsmulAddMonoidHom_range_prod, AddSubgroup.index_prod,
    AddSubgroup.index_range_nsmul, AddSubgroup.index_range,
    nsmulAddMonoidHom_ker_prod, Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv,
    Nat.card_prod, hkerF]
  simp

open Module in

theorem CommGroup.card_modPow (G : Type*) [CommGroup G] [IsMulFG G] {n : ℕ} (hn : n ≠ 0) :
    Nat.card (G ⧸ (powMonoidHom n : G →* G).range) =
      n ^ finrank ℤ (Additive G) * Nat.card (powMonoidHom n : G →* G).ker := by
  have hrange : (powMonoidHom n : G →* G).range =
      AddSubgroup.toSubgroup' (nsmulAddMonoidHom (α := Additive G) n).range := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨Additive.ofMul y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y.toMul, hy⟩⟩
  have hker : (powMonoidHom n : G →* G).ker =
      AddSubgroup.toSubgroup' (nsmulAddMonoidHom (α := Additive G) n).ker := by
    ext x
    exact Iff.rfl
  rw [hrange, hker, ← Subgroup.index_eq_card]
  exact AddSubgroup.index_range_nsmul_of_fg (Additive G) hn

theorem Units.card_ker_powMonoidHom_two (R : Type*) [CommRing R] [IsDomain R]
    (h2 : ringChar R ≠ 2) :
    Nat.card ((powMonoidHom 2 : Rˣ →* Rˣ).ker) = 2 := by
  have hker : (powMonoidHom 2 : Rˣ →* Rˣ).ker = Subgroup.zpowers (-1 : Rˣ) := by
    ext x
    rw [MonoidHom.mem_ker, powMonoidHom_apply]
    constructor
    · intro hx
      have : (x : R) * x = 1 := by
        rw [← Units.val_mul, ← sq, hx, Units.val_one]
      rcases mul_self_eq_one_iff.mp this with h | h
      · exact ⟨0, by ext; simp [h]⟩
      · exact ⟨1, by ext; simp [h]⟩
    · rintro ⟨k, rfl⟩
      calc ((-1 : Rˣ) ^ k) ^ 2 = ((-1 : Rˣ) ^ 2) ^ k := by group
        _ = 1 := by simp
  rw [hker, Nat.card_zpowers, orderOf_neg_one, ite_eq_right h2]

open Module in

theorem Units.card_modPow_two (R : Type*) [CommRing R] [IsDomain R] [IsMulFG Rˣ]
    (h2 : ringChar R ≠ 2) :
    Nat.card (Units.modPow R 2) = 2 ^ (finrank ℤ (Additive Rˣ) + 1) := by
  rw [Units.modPow, CommGroup.card_modPow Rˣ two_ne_zero, Units.card_ker_powMonoidHom_two R h2,
    pow_succ]

open Module in

theorem AddCommGroup.nonempty_addEquiv_int_of_finrank_le_one {G : Type*} [AddCommGroup G]
    [IsAddFG G] [HasUniqueDiv G] [Nontrivial G] (h : Module.finrank ℤ G ≤ 1) :
    Nonempty (G ≃+ ℤ) := by
  have hfin : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr ‹_›
  have h1 : Module.finrank ℤ G = 1 := le_antisymm h Module.finrank_pos
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ G) = 1 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, h1]
  obtain ⟨u⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hcard
  exact ⟨((Module.Free.chooseBasis ℤ G).equiv (Basis.singleton Unit ℤ)
    (Equiv.equivPUnit _)).toAddEquiv⟩

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

variable (S : Set (HeightOneSpectrum R))

noncomputable def sUnitValuation : S.unit K →* (S → Multiplicative ℤ) where
  toFun x v := (v : HeightOneSpectrum R).valuationOfNeZero (x : Kˣ)
  map_one' := funext fun _ ↦ map_one _
  map_mul' x y := by simp only [Subgroup.coe_mul, map_mul]; rfl

@[simp]
lemma sUnitValuation_apply (x : S.unit K) (v : S) :
    sUnitValuation K S x v = (v : HeightOneSpectrum R).valuationOfNeZero (x : Kˣ) :=
  rfl

theorem ker_sUnitValuation :
    (sUnitValuation K S).ker =
      ((∅ : Set (HeightOneSpectrum R)).unit K).subgroupOf (S.unit K) := by
  ext x
  simp only [MonoidHom.mem_ker, funext_iff, Pi.one_apply, sUnitValuation_apply,
    Subgroup.mem_subgroupOf]
  refine ⟨fun hx v _ ↦ ?_, fun hx v ↦ ?_⟩
  · by_cases hv : v ∈ S
    · simpa using (v.valuationOfNeZero_eq_iff (x : Kˣ) 1).mp (hx ⟨v, hv⟩)
    · exact x.property v hv
  · exact (v.1.valuationOfNeZero_eq_iff (x : Kˣ) 1).mpr (by
      simpa using hx v.1 (Set.notMem_empty _))

variable (R) in

noncomputable def unitsEquivEmptyUnit : Rˣ ≃* (∅ : Set (HeightOneSpectrum R)).unit K :=
  let e₁ : R ≃ₐ[R] (⊥ : Subalgebra R K) :=
    (Algebra.botEquivOfInjective (IsFractionRing.injective R K)).symm
  let e₂ : (⊥ : Subalgebra R K) ≃ₐ[R] (∅ : Set (HeightOneSpectrum R)).integer K :=
    Subalgebra.equivOfEq _ _ (IsDedekindDomain.integer_empty R K).symm
  (Units.mapEquiv (e₁.trans e₂).toRingEquiv.toMulEquiv).trans (Set.unitEquivUnitsInteger _ K).symm

@[simp]
lemma coe_unitsEquivEmptyUnit (a : Rˣ) :
    ((unitsEquivEmptyUnit R K a : ↥((∅ : Set (HeightOneSpectrum R)).unit K)) : Kˣ) =
      Units.map (algebraMap R K : R →* K) a :=
  Units.ext rfl

theorem fg_sUnit [IsMulFG Rˣ] (hS : S.Finite) : IsMulFG (S.unit K) := by
  have : Finite S := hS.to_subtype
  refine Group.fg_of_fg_ker_of_fg_range (sUnitValuation K S) ?_ (Subgroup.fg_of_commGroup_fg _)
  rw [ker_sUnitValuation]
  have : IsMulFG ((∅ : Set (HeightOneSpectrum R)).unit K) :=
    Group.fg_of_surjective (f := (unitsEquivEmptyUnit R K).toMonoidHom)
      (unitsEquivEmptyUnit R K).surjective
  have hle : (∅ : Set (HeightOneSpectrum R)).unit K ≤ S.unit K := Set.unit_mono S.empty_subset
  exact Group.fg_of_surjective
    (f := (Subgroup.subgroupOfEquivOfLe hle).symm.toMonoidHom)
    (Subgroup.subgroupOfEquivOfLe hle).symm.surjective

section Rank

open Module

noncomputable def sUnitLog : Additive (S.unit K) →ₗ[ℤ] (S → ℤ) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun x w ↦ Multiplicative.toAdd (sUnitValuation K S (Additive.toMul x) w)
      map_zero' := by ext w; simp
      map_add' := fun x y ↦ by ext w; simp }

@[simp]
lemma sUnitLog_apply (x : Additive (S.unit K)) (w : S) :
    sUnitLog K S x w = Multiplicative.toAdd (sUnitValuation K S (Additive.toMul x) w) :=
  rfl

lemma mem_ker_sUnitLog_iff (x : Additive (S.unit K)) :
    x ∈ LinearMap.ker (sUnitLog K S) ↔
      Additive.toMul x ∈ MonoidHom.ker (sUnitValuation K S) := by
  simp only [LinearMap.mem_ker, MonoidHom.mem_ker]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · ext w
    have h2 : Multiplicative.toAdd (sUnitValuation K S (Additive.toMul x) w) = 0 :=
      congrFun hx w
    simpa using toAdd_eq_zero.mp h2
  · ext w
    show Multiplicative.toAdd (sUnitValuation K S (Additive.toMul x) w) = 0
    rw [hx]
    rfl

noncomputable def sUnitLogKerEquiv : ↥(LinearMap.ker (sUnitLog K S)) ≃ₗ[ℤ] Additive Rˣ :=
  have ekermul : ↥(MonoidHom.ker (sUnitValuation K S)) ≃* Rˣ :=
    ((unitsEquivEmptyUnit R K).trans <|
      ((Subgroup.subgroupOfEquivOfLe (Set.unit_mono S.empty_subset)).symm.trans
        (MulEquiv.subgroupCongr (ker_sUnitValuation K S)).symm)).symm
  AddEquiv.toIntLinearEquiv <|
    AddEquiv.trans
      { toFun := fun x ↦ Additive.ofMul (⟨Additive.toMul x.1, (mem_ker_sUnitLog_iff K S _).mp x.2⟩ :
          ↥(MonoidHom.ker (sUnitValuation K S)))
        invFun := fun y ↦ ⟨Additive.ofMul ((Additive.toMul y : _) : S.unit K),
          (mem_ker_sUnitLog_iff K S _).mpr (Additive.toMul y).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
      (MulEquiv.toAdditive ekermul)

variable [Finite (ClassGroup R)]

lemma exists_sUnit_valuation_single (v : S) :
    ∃ (x : S.unit K) (n : ℤ), n ≠ 0 ∧ sUnitValuation K S x v = Multiplicative.ofAdd n ∧
      ∀ w : S, w ≠ v → sUnitValuation K S x w = 1 := by
  classical
  obtain ⟨h, π, hpos, hπ0, hπ⟩ := (v : HeightOneSpectrum R).exists_pow_eq_span
  have hπK : algebraMap R K π ≠ 0 :=
    fun h0 ↦ hπ0 (IsFractionRing.injective R K (h0.trans (map_zero _).symm))

  have hmem : Units.mk0 (algebraMap R K π) hπK ∈ S.unit K := fun w hw ↦
    HeightOneSpectrum.valuation_algebraMap_eq_one_of_pow_eq_span
      (fun hc ↦ hw (by rw [hc]; exact v.2)) hπ

  have hval (w : S) : Multiplicative.toAdd
      (sUnitValuation K S ⟨Units.mk0 (algebraMap R K π) hπK, hmem⟩ w) =
        -(if (w : HeightOneSpectrum R) = v then (h : ℤ) else 0) := by
    show Multiplicative.toAdd
      ((w : HeightOneSpectrum R).valuationOfNeZero (Units.mk0 (algebraMap R K π) hπK)) = _
    rw [toAdd_valuationOfNeZero, Units.val_mk0, ← coeIdeal_span_singleton, ← hπ, coeIdeal_pow,
      count_pow, count_maximal]
    simp only [mul_ite, mul_one, mul_zero]
    exact congrArg Neg.neg (if_congr eq_comm rfl rfl)
  refine ⟨⟨Units.mk0 (algebraMap R K π) hπK, hmem⟩, -(h : ℤ),
    neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hpos.ne'), ?_, fun w hne ↦ ?_⟩
  · exact Multiplicative.toAdd.injective (by rw [toAdd_ofAdd, hval v, ite_eq_left rfl])
  · exact Multiplicative.toAdd.injective (by
      rw [toAdd_one, hval w, ite_eq_right (fun hc ↦ hne (Subtype.ext hc)), neg_zero])

open Module in

lemma finrank_range_sUnitLog (hS : S.Finite) :
    finrank ℤ ↥(LinearMap.range (sUnitLog K S)) = S.ncard := by
  classical
  have hSfin : Finite S := hS.to_subtype
  have hSfin' : Fintype S := Fintype.ofFinite S
  choose x n hn hxv hxw using fun v : S ↦ exists_sUnit_valuation_single K S v
  have hψx (v w : S) : sUnitLog K S (Additive.ofMul (x v)) w = if w = v then n v else 0 := by
    rw [sUnitLog_apply]
    rcases eq_or_ne w v with rfl | hne
    · rw [ite_eq_left rfl, toMul_ofMul, hxv w, toAdd_ofAdd]
    · rw [ite_eq_right hne, toMul_ofMul, hxw v w hne, toAdd_one]
  have hfam : LinearIndependent ℤ fun v : S ↦ sUnitLog K S (Additive.ofMul (x v)) := by
    refine linearIndependent_of_diagonal (fun v ↦ ?_) (fun v w hne ↦ ?_)
    · rw [hψx v v, ite_eq_left rfl]
      exact hn v
    · rw [hψx v w, ite_eq_right hne]
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  refine le_antisymm ?_ ?_
  · have h := Submodule.finrank_le (LinearMap.range (sUnitLog K S))
    rwa [finrank_fintype_fun_eq_card] at h
  · have hfam' : LinearIndependent ℤ fun v : S ↦
        (⟨sUnitLog K S (Additive.ofMul (x v)), LinearMap.mem_range_self _ _⟩ :
          ↥(LinearMap.range (sUnitLog K S))) :=
      hfam.of_comp (LinearMap.range (sUnitLog K S)).subtype
    exact hfam'.fintype_card_le_finrank

open Module in

theorem finrank_sUnit [IsMulFG Rˣ] (hS : S.Finite) :
    finrank ℤ (Additive (S.unit K)) = finrank ℤ (Additive Rˣ) + S.ncard := by
  have hFG : IsMulFG (S.unit K) := fg_sUnit K S hS

  have hadd := Submodule.rank_quotient_add_rank (LinearMap.ker (sUnitLog K S))
  have hM := rank_lt_aleph0 ℤ (Additive (S.unit K))
  rw [← hadd] at hM
  have htn := congrArg Cardinal.toNat hadd
  rw [Cardinal.toNat_add (le_self_add.trans_lt hM) (le_add_self.trans_lt hM)] at htn

  have h₁ := congrArg Cardinal.toNat (LinearMap.quotKerEquivRange (sUnitLog K S)).lift_rank_eq
  have h₂ := congrArg Cardinal.toNat (sUnitLogKerEquiv K S).lift_rank_eq
  simp only [Cardinal.toNat_lift] at h₁ h₂
  rw [h₁, h₂] at htn
  rw [show Cardinal.toNat (Module.rank ℤ ↥(LinearMap.range (sUnitLog K S))) =
      finrank ℤ ↥(LinearMap.range (sUnitLog K S)) from rfl, finrank_range_sUnitLog K S hS] at htn
  have htn' : S.ncard + finrank ℤ (Additive Rˣ) = finrank ℤ (Additive (S.unit K)) := htn
  rw [← htn', Nat.add_comm]

end Rank

variable (S : Set (HeightOneSpectrum R)) (n : ℕ)

noncomputable def sUnitToSelmer : S.unit K →* selmerGroup (K := K) (S := S) (n := n) where
  toFun x := ⟨QuotientGroup.mk (x : Kˣ), fun v hv ↦ by
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff]
    have : v.valuationOfNeZero (x : Kˣ) = 1 :=
      (v.valuationOfNeZero_eq_iff (x : Kˣ) 1).mpr (by rw [x.property v hv, WithZero.coe_one])
    simp [this]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
lemma coe_sUnitToSelmer (x : S.unit K) :
    (sUnitToSelmer K S n x : Units.modPow K n) = QuotientGroup.mk (x : Kˣ) :=
  rfl

noncomputable def sUnitModPowToSelmer :
    (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) →*
      selmerGroup (K := K) (S := S) (n := n) :=
  QuotientGroup.lift _ (sUnitToSelmer K S n) <| by
    rintro _ ⟨x, rfl⟩
    refine Subtype.ext ?_
    exact (QuotientGroup.eq_one_iff _).mpr ⟨(x : Kˣ), rfl⟩

@[simp]
lemma range_sUnitModPowToSelmer :
    (sUnitModPowToSelmer K S n).range = (sUnitToSelmer K S n).range := by
  ext
  exact ⟨by rintro ⟨y, rfl⟩; induction y using QuotientGroup.induction_on with
    | H y => exact ⟨y, rfl⟩, fun ⟨y, hy⟩ ↦ ⟨QuotientGroup.mk y, hy⟩⟩

lemma SInteger.valuationOfNeZero_heightOneSpectrumEquiv (v : {v : HeightOneSpectrum R // v ∉ S})
    (u : Kˣ) : (SInteger.heightOneSpectrumEquiv K S v).valuationOfNeZero u
      = (v : HeightOneSpectrum R).valuationOfNeZero u := by
  rw [← WithZero.coe_inj,
    show ((_ : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) = _ from
      HeightOneSpectrum.valuationOfNeZero_eq _ u, HeightOneSpectrum.valuationOfNeZero_eq,
    SInteger.valuation_heightOneSpectrumEquiv K S v (u : K)]

lemma mem_selmerGroup_iff_unitsNDivisible (u : Kˣ) :
    (QuotientGroup.mk u : Units.modPow K n) ∈ selmerGroup (R := R) (K := K) (S := S) (n := n) ↔
      u ∈ unitsNDivisible (S.integer K) K n := by
  rw [mem_unitsNDivisible, ← (SInteger.heightOneSpectrumEquiv K S).forall_congr_right,
    Subtype.forall]
  exact forall₂_congr fun v hv ↦ by
    rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff,
      ← SInteger.valuationOfNeZero_heightOneSpectrumEquiv K S ⟨v, hv⟩,
      toAdd_valuationOfNeZero, Int.dvd_neg]

noncomputable def selmerGroupFromUnits :
    unitsNDivisible (S.integer K) K n →* selmerGroup (R := R) (K := K) (S := S) (n := n) :=
  (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range).restrict
    fun u hu ↦ (mem_selmerGroup_iff_unitsNDivisible K S n u).mpr hu

@[simp] lemma coe_selmerGroupFromUnits (u : unitsNDivisible (S.integer K) K n) :
    (selmerGroupFromUnits K S n u : Units.modPow K n) = QuotientGroup.mk (u : Kˣ) := rfl

lemma selmerGroupFromUnits_surjective :
    Function.Surjective (selmerGroupFromUnits K S n) := by
  intro ⟨c, hc⟩
  induction c using QuotientGroup.induction_on with
  | H u =>
    exact ⟨⟨u, (mem_selmerGroup_iff_unitsNDivisible K S n u).mp hc⟩, rfl⟩

lemma ker_selmerGroupFromUnits_le [NeZero n] :
    (selmerGroupFromUnits K S n).ker ≤ (nthRootClass (S.integer K) K n).ker := by
  intro u hu
  rw [MonoidHom.mem_ker] at hu ⊢
  have : (QuotientGroup.mk (u : Kˣ) : Units.modPow K n) = 1 := congrArg Subtype.val hu
  obtain ⟨w, hw⟩ := (QuotientGroup.eq_one_iff _).mp this
  exact (nthRootClass_eq_one_iff _ _ (NeZero.ne n) u).mpr ⟨1, w, by
    rw [map_one, one_mul]; exact hw⟩

noncomputable def toSClassGroup [NeZero n] :
    selmerGroup (R := R) (K := K) (S := S) (n := n) →* ClassGroup (S.integer K) :=
  (QuotientGroup.lift _ (nthRootClass (S.integer K) K n)
      (ker_selmerGroupFromUnits_le K S n)).comp
    (QuotientGroup.quotientKerEquivOfSurjective _
      (selmerGroupFromUnits_surjective K S n)).symm.toMonoidHom

lemma toSClassGroup_selmerGroupFromUnits [NeZero n] (u : unitsNDivisible (S.integer K) K n) :
    toSClassGroup K S n (selmerGroupFromUnits K S n u) =
      nthRootClass (S.integer K) K n u := by
  have h : (QuotientGroup.quotientKerEquivOfSurjective _
      (selmerGroupFromUnits_surjective K S n)).symm (selmerGroupFromUnits K S n u) =
        QuotientGroup.mk u := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  rw [toSClassGroup, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h, QuotientGroup.lift_mk']

lemma coe_unitEquivUnitsInteger_symm (a : (S.integer K)ˣ) :
    ((S.unitEquivUnitsInteger K).symm a : Kˣ) =
      Units.map (algebraMap (S.integer K) K : S.integer K →* K) a := by
  apply Units.ext
  rw [Set.unitEquivUnitsInteger_symm_apply_coe]
  rfl

theorem ker_toSClassGroup [NeZero n] :
    (toSClassGroup K S n).ker = (sUnitToSelmer K S n).range := by
  ext x
  obtain ⟨u, rfl⟩ := selmerGroupFromUnits_surjective K S n x
  rw [MonoidHom.mem_ker, toSClassGroup_selmerGroupFromUnits,
    nthRootClass_eq_one_iff _ _ (NeZero.ne n)]
  simp only [MonoidHom.mem_range, Subtype.ext_iff, coe_sUnitToSelmer, coe_selmerGroupFromUnits,
    Units.modPow.mk_eq_mk_iff]
  refine (S.unitEquivUnitsInteger K).symm.toEquiv.exists_congr fun a ↦ exists_congr fun w ↦ ?_
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, coe_unitEquivUnitsInteger_symm,
    eq_comm]

theorem range_toSClassGroup [NeZero n] :
    (toSClassGroup K S n).range =
      (powMonoidHom n : ClassGroup (S.integer K) →* ClassGroup (S.integer K)).ker := by
  ext c
  rw [MonoidHom.mem_ker, powMonoidHom_apply]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨u, rfl⟩ := selmerGroupFromUnits_surjective K S n x
    rw [toSClassGroup_selmerGroupFromUnits, nthRootClass_apply, ← map_pow, nthRootHom_pow]
    exact ClassGroup.mk_eq_one_iff_exists.mpr ⟨(u : Kˣ), rfl⟩
  · intro hc
    obtain ⟨I, rfl⟩ : ∃ I, ClassGroup.mk K I = c :=
      ClassGroup.induction (K := K) (fun I ↦ ⟨I, rfl⟩) c
    rw [← map_pow, ClassGroup.mk_eq_one_iff_exists] at hc
    obtain ⟨x, hx⟩ := hc
    have hcount (v : HeightOneSpectrum (S.integer K)) :
        count K v ((toPrincipalIdeal (S.integer K) K x : (FractionalIdeal (S.integer K)⁰ K)ˣ) :
            FractionalIdeal (S.integer K)⁰ K) =
          n * count K v ((I : (FractionalIdeal (S.integer K)⁰ K)ˣ) :
            FractionalIdeal (S.integer K)⁰ K) := by
      rw [hx, Units.val_pow_eq_pow_val, count_pow]
    have hmem : x ∈ unitsNDivisible (S.integer K) K n := fun v ↦ by
      rw [hcount v]; exact Dvd.intro _ rfl
    refine ⟨selmerGroupFromUnits K S n ⟨x, hmem⟩, ?_⟩
    rw [toSClassGroup_selmerGroupFromUnits, nthRootClass_apply]
    congr 1
    refine count_injective fun v ↦ ?_
    rw [nthRootHom_apply, count_nthRootFun, coe_unitsNDivisibleToNDivisible, hcount v,
      Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (NeZero.ne n))]

variable (R) in

theorem finite_selmerGroup [Finite (ClassGroup R)] [IsMulFG Rˣ] (hS : S.Finite) [NeZero n] :
    Finite (selmerGroup (K := K) (S := S) (n := n)) := by
  have := fg_sUnit K S hS
  have hker : Finite (toSClassGroup K S n).ker := by
    rw [ker_toSClassGroup, ← range_sUnitModPowToSelmer]
    have := Subgroup.finiteIndex_range_powMonoidHom_of_fg (S.unit K) (NeZero.ne n)
    exact Finite.Set.finite_range _
  have hquot : Finite (selmerGroup (K := K) (S := S) (n := n) ⧸ (toSClassGroup K S n).ker) :=
    .of_injective _ (QuotientGroup.kerLift_injective (toSClassGroup K S n))
  exact Finite.of_subgroup_quotient (toSClassGroup K S n).ker

theorem sUnitToSelmer_surjective [NeZero n] [Subsingleton (ClassGroup (S.integer K))] :
    Function.Surjective (sUnitToSelmer K S n) := fun x ↦ by
  have hx : x ∈ (sUnitToSelmer K S n).range := by
    rw [← ker_toSClassGroup, MonoidHom.mem_ker]
    exact Subsingleton.elim _ _
  exact hx

theorem card_selmerGroup_le [NeZero n] [IsMulFG Rˣ] (hS : S.Finite)
    [Subsingleton (ClassGroup (S.integer K))] :
    Nat.card (selmerGroup (K := K) (S := S) (n := n)) ≤
      Nat.card (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) := by
  have := fg_sUnit K S hS
  have := Subgroup.finiteIndex_range_powMonoidHom_of_fg (S.unit K) (NeZero.ne n)
  refine Nat.card_le_card_of_surjective (sUnitModPowToSelmer K S n) fun x ↦ ?_
  obtain ⟨u, hu⟩ := sUnitToSelmer_surjective K S n x
  exact ⟨QuotientGroup.mk u, hu⟩

theorem card_selmerGroup_empty_le [NeZero n] [IsMulFG Rˣ] [Subsingleton (ClassGroup R)] :
    Nat.card (selmerGroup (K := K) (S := (∅ : Set (HeightOneSpectrum R))) (n := n)) ≤
      Nat.card (Units.modPow R n) := by
  refine (card_selmerGroup_le K ∅ n Set.finite_empty).trans_eq ?_
  exact Nat.card_congr
    (QuotientGroup.congrRangePowMonoidHom (unitsEquivEmptyUnit K (R := R)).symm n).toEquiv

section Etale

variable {ι : Type*} (L : ι → Type*) [(i : ι) → Field (L i)]
  (B : (i : ι) → Type*) [(i : ι) → CommRing (B i)] [(i : ι) → IsDedekindDomain (B i)]
  [(i : ι) → Algebra (B i) (L i)] [(i : ι) → IsFractionRing (B i) (L i)]
  (S : (i : ι) → Set (HeightOneSpectrum (B i))) (n : ℕ)

noncomputable def selmerGroupPi : Subgroup ((i : ι) → Units.modPow (L i) n) :=
  Subgroup.pi Set.univ fun i ↦ selmerGroup (R := B i) (K := L i) (S := S i) (n := n)

lemma mem_selmerGroupPi_iff (x : (i : ι) → Units.modPow (L i) n) :
    x ∈ selmerGroupPi L B S n ↔
      ∀ i, x i ∈ selmerGroup (R := B i) (K := L i) (S := S i) (n := n) := by
  simp [selmerGroupPi, Subgroup.mem_pi]

theorem finite_selmerGroupPi [Finite ι] [(i : ι) → Finite (ClassGroup (B i))]
    [(i : ι) → IsMulFG (B i)ˣ] (hS : ∀ i, (S i).Finite) [NeZero n] :
    Finite (selmerGroupPi L B S n) := by
  have (i : ι) : Finite (selmerGroup (R := B i) (K := L i) (S := S i) (n := n)) :=
    finite_selmerGroup (B i) (L i) (S i) n (hS i)
  exact .of_injective (fun x i ↦ (⟨x.1 i, (mem_selmerGroupPi_iff L B S n x.1).mp x.2 i⟩ :
    selmerGroup (R := B i) (K := L i) (S := S i) (n := n)))
    fun x y hxy ↦ Subtype.ext <| funext fun i ↦ congrArg Subtype.val (congrFun hxy i)

variable {A : Type*} [CommRing A]

noncomputable def selmerGroupOfEquiv
    (e : Units.modPow A n ≃* ((i : ι) → Units.modPow (L i) n)) :
    Subgroup (Units.modPow A n) :=
  (selmerGroupPi L B S n).comap e.toMonoidHom

lemma mem_selmerGroupOfEquiv_iff (e : Units.modPow A n ≃* ((i : ι) → Units.modPow (L i) n))
    (x : Units.modPow A n) :
    x ∈ selmerGroupOfEquiv L B S n e ↔
      ∀ i, e x i ∈ selmerGroup (R := B i) (K := L i) (S := S i) (n := n) := by
  simp [selmerGroupOfEquiv, selmerGroupPi, Subgroup.mem_pi]

theorem finite_selmerGroupOfEquiv [Finite ι] [(i : ι) → Finite (ClassGroup (B i))]
    [(i : ι) → IsMulFG (B i)ˣ] (hS : ∀ i, (S i).Finite) [NeZero n]
    (e : Units.modPow A n ≃* ((i : ι) → Units.modPow (L i) n)) :
    Finite (selmerGroupOfEquiv L B S n e) := by
  have := finite_selmerGroupPi L B S n hS
  exact .of_injective (fun x ↦ (⟨e x.1, x.2⟩ : selmerGroupPi L B S n))
    fun x y hxy ↦ Subtype.ext <| e.injective <| congrArg Subtype.val hxy

end Etale

section NumberField

open NumberField

variable (F : Type*) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (n : ℕ)

theorem finite_selmerGroup_of_numberField [NeZero n] (hS : S.Finite) :
    Finite (selmerGroup (K := F) (S := S) (n := n)) :=
  finite_selmerGroup (𝓞 F) F S n hS

open Module in

theorem finrank_sUnit_of_numberField (hS : S.Finite) :
    finrank ℤ (Additive (S.unit F)) = NumberField.Units.rank F + S.ncard := by
  rw [finrank_sUnit F S hS, NumberField.Units.finrank_eq]

end NumberField

end IsDedekindDomain

end
