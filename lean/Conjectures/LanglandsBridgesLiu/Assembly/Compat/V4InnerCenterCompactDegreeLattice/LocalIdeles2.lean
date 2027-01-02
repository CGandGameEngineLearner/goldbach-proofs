-- Adapted from community proof Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.LocalIdeles2.
-- Source revision 53c4652e341906435b0aae45885bd5a229d2afa3, original SHA256 78bb5bc7915f5f898eb6c39e79445c9534b7eb1f5864884caa594c2ecf283879.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.Picard
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart4
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.EqsGroup
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.OrdComplete
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.GlobalDeg
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.LocalIdeles
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity.Degree

noncomputable section
namespace ICCDL
open LB4Liuxiv LB4Liuxiv.FunctionFieldIdeleDivisor LB4Liuxiv.FunctionFieldPrincipalDegree

section GaloisPlaces

open Classical in
private lemma valSubring_eq_of_center_eq {F L : Type} [Field F] [Field L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    (v : ValuationSubring F) [IsDiscreteValuationRing v]
    (w1 w2 : ValuationSubring L)
    (hw1 : w1.comap (algebraMap F L) = v) (hw2 : w2.comap (algebraMap F L) = v)
    (h1 : (integralClosure v L).toSubring ≤ w1.toSubring)
    (h2 : (integralClosure v L).toSubring ≤ w2.toSubring)
    (heq : Ideal.comap (Subring.inclusion h1) (IsLocalRing.maximalIdeal w1) =
           Ideal.comap (Subring.inclusion h2) (IsLocalRing.maximalIdeal w2)) :
    w1 = w2 := by
  let RL := integralClosure v L
  obtain ⟨_, _, _, hFrac, _⟩ := integralClosure_dvr_setup (F := F) (L := L) v
  have hsub : ∀ (wa wb : ValuationSubring L) (hwa : wa.comap (algebraMap F L) = v)
      (hwb : wb.comap (algebraMap F L) = v)
      (ha : RL.toSubring ≤ wa.toSubring) (hb_le : RL.toSubring ≤ wb.toSubring),
      Ideal.comap (Subring.inclusion ha) (IsLocalRing.maximalIdeal wa) =
      Ideal.comap (Subring.inclusion hb_le) (IsLocalRing.maximalIdeal wb) → wa ≤ wb :=
    fun wa wb hwa hwb ha hb_le he => by
    let pa : Ideal RL := Ideal.comap (Subring.inclusion ha) (IsLocalRing.maximalIdeal wa)
    let pb : Ideal RL := Ideal.comap (Subring.inclusion hb_le) (IsLocalRing.maximalIdeal wb)
    have hda := dvr_and_prime_of_comap (F := F) (L := L) v wa hwa
    have hdb := dvr_and_prime_of_comap (F := F) (L := L) v wb hwb
    haveI : pa.IsPrime := hda.2.1
    have hp_mem_a : ∀ x : RL, x ∈ pa ↔ wa.valuation x.val < 1 := hda.2.2.2.2
    have hp_mem_b : ∀ x : RL, x ∈ pb ↔ wb.valuation x.val < 1 := hdb.2.2.2.2
    intro y hy
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := RL) y
    have hb_ne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hb_v : b.val ≠ 0 := fun h0 => hb_ne (Subtype.ext h0)
    by_contra hnot
    have hwb_gt : 1 < wb.valuation y := lt_of_not_ge fun hle => hnot ((wb.valuation_le_one_iff y).mp hle)
    have hwa_le : wa.valuation y ≤ 1 := (wa.valuation_le_one_iff y).mpr hy
    have hdiv_eq : a.val = y * b.val := by
      calc a.val = (algebraMap RL L a / algebraMap RL L b) * b.val := (div_mul_cancel₀ _ hb_v).symm
        _ = y * b.val := by rw [hab]
    have hbv_pos : 0 < wb.valuation b.val := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hb_v)
    have h_lt_ab : wb.valuation b.val < wb.valuation a.val := by
      calc wb.valuation b.val = 1 * wb.valuation b.val := (one_mul _).symm
        _ < wb.valuation y * wb.valuation b.val := mul_lt_mul_of_pos_right hwb_gt hbv_pos
        _ = wb.valuation a.val := by rw [← map_mul, ← hdiv_eq]
    have h_le_ab : wa.valuation a.val ≤ wa.valuation b.val := by
      calc wa.valuation a.val = wa.valuation y * wa.valuation b.val := by rw [hdiv_eq, map_mul]
        _ ≤ 1 * wa.valuation b.val := mul_le_mul_left hwa_le _
        _ = wa.valuation b.val := one_mul _
    haveI : IsDedekindDomain RL := integralClosure.isDedekindDomain v F L
    let Loc := Localization.AtPrime pa
    haveI : IsDiscreteValuationRing Loc :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain RL hda.2.2.1 _
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Loc
    have hbp_ne : algebraMap RL Loc b ≠ 0 := fun h0 =>
      hb_ne (IsLocalization.injective Loc pa.primeCompl_le_nonZeroDivisors (by simpa using h0))
    have ha_ne : a ≠ 0 := fun h0 => by
      rw [h0, show (0 : RL).val = 0 from rfl, map_zero] at h_lt_ab; exact h_lt_ab.not_ge zero_le
    have hap_ne : algebraMap RL Loc a ≠ 0 := fun h0 =>
      ha_ne (IsLocalization.injective Loc pa.primeCompl_le_nonZeroDivisors (by simpa using h0))
    obtain ⟨ma, ua, hua⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hap_ne hϖ
    obtain ⟨mb, ub, hub⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hbp_ne hϖ
    have hval_loc : ∀ (wc : ValuationSubring L) (hc : RL.toSubring ≤ wc.toSubring)
        (pc : Ideal RL) (hp_mem_c : ∀ x : RL, x ∈ pc ↔ wc.valuation x.val < 1)
        (hcp : pc = Ideal.comap (Subring.inclusion hc) (IsLocalRing.maximalIdeal wc))
        (hec : pc = pa),
        ∃ φ : Loc →+* L, (∀ r : RL, φ (algebraMap RL Loc r) = r.val) ∧
          (∀ u : Locˣ, wc.valuation (φ u.val) = 1) ∧ wc.valuation (φ ϖ) < 1 :=
      fun wc hc pc hp_mem_c hcp hec => by
      let incRL : RL →+* wc :=
        { toFun := fun x => ⟨x.val, hc x.property⟩
          map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
      have hu : ∀ s : pa.primeCompl, IsUnit (incRL s.val) := fun s =>
        IsLocalRing.notMem_maximalIdeal.mp (show s.val ∉ Ideal.comap (Subring.inclusion hc)
          (IsLocalRing.maximalIdeal wc) by rw [← hcp, hec]; exact s.property)
      let φ0 : Loc →+* wc := IsLocalization.lift (M := pa.primeCompl) (g := incRL) hu
      let φ : Loc →+* L := wc.subtype.comp φ0
      refine ⟨φ, fun r => by change (φ0 (algebraMap RL Loc r)).val = r.val; rw [IsLocalization.lift_eq]; rfl,
        fun u => by
          have hle1 : wc.valuation (φ u.val) ≤ 1 := (wc.valuation_le_one_iff _).mpr (φ0 u.val).property
          have hle2 : wc.valuation (φ u.inv) ≤ 1 := (wc.valuation_le_one_iff _).mpr (φ0 u.inv).property
          have hm : φ u.val * φ u.inv = 1 := by rw [← map_mul, u.val_inv, map_one]
          have hpos : 0 < wc.valuation (φ u.val) :=
            zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr fun h0 => by rw [h0, zero_mul] at hm; exact zero_ne_one hm)
          exact le_antisymm hle1 ((inv_le_one₀ hpos).mp (by rwa [eq_inv_of_mul_eq_one_right hm, map_inv₀] at hle2)),
        by
          obtain ⟨c, s, hcs⟩ := IsLocalization.exists_mk'_eq pa.primeCompl ϖ
          have hϖ_m : ϖ ∈ IsLocalRing.maximalIdeal Loc := hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ
          have hcp_c : c ∈ pc := hec.symm ▸ (IsLocalization.AtPrime.to_map_mem_maximal_iff Loc pa c).mp (by
            have : algebraMap RL Loc c = ϖ * algebraMap RL Loc s.val := by
              rw [← hcs, mul_comm, IsLocalization.mk'_spec']
            rw [this]; exact Ideal.mul_mem_right _ _ hϖ_m)
          have hvs : wc.valuation s.val.val = 1 := by
            have hle1 : wc.valuation s.val.val ≤ 1 := (wc.valuation_le_one_iff _).mpr (hc s.val.property)
            have hu_s := hu s
            have hinv := (wc.valuation_le_one_iff _).mpr hu_s.unit.inv.property
            have hm : (hu_s.unit.inv.val : L) * s.val.val = 1 := by
              have h1 : (hu_s.unit.inv * hu_s.unit.val).val = (1 : wc).val := congrArg Subtype.val hu_s.unit.inv_val
              rw [hu_s.unit_spec] at h1; exact h1
            have hpos : 0 < wc.valuation s.val.val :=
              zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr fun h0 => by rw [h0, mul_zero] at hm; exact zero_ne_one hm)
            exact le_antisymm hle1 ((inv_le_one₀ hpos).mp (by rwa [eq_inv_of_mul_eq_one_left hm, map_inv₀] at hinv))
          have hm : φ ϖ * s.val.val = c.val := by
            have h1 : φ (ϖ * algebraMap RL Loc s.val) = φ (algebraMap RL Loc c) := by
              rw [← hcs, mul_comm, IsLocalization.mk'_spec']
            rw [map_mul] at h1
            change φ ϖ * (φ0 (algebraMap RL Loc s.val)).val = (φ0 (algebraMap RL Loc c)).val at h1
            rw [IsLocalization.lift_eq, IsLocalization.lift_eq] at h1
            exact h1
          have := congrArg wc.valuation hm; rw [map_mul, hvs, mul_one] at this
          rw [this]; exact (hp_mem_c c).mp hcp_c⟩
    obtain ⟨φa, hφa_r, hφa_u, hφa_ϖ⟩ := hval_loc wa ha pa hp_mem_a rfl rfl
    obtain ⟨φb, hφb_r, hφb_u, hφb_ϖ⟩ := hval_loc wb hb_le pb hp_mem_b rfl he.symm
    have hmb_le_ma : mb ≤ ma := by
      by_contra hlt; push Not at hlt
      have ha_gt : wa.valuation b.val < wa.valuation a.val := by
        rw [← hφa_r a, ← hφa_r b, hua, hub, map_mul, map_mul, map_pow, map_pow,
          map_mul, map_mul, map_pow, map_pow, hφa_u, hφa_u, one_mul, one_mul]
        have hpos : 0 < wa.valuation (φa ϖ) := by
          by_contra h0; push Not at h0
          have hz := (Valuation.zero_iff _).mp (le_antisymm h0 zero_le)
          have hinj : Function.Injective φa := fun x y hxy => by
            obtain ⟨r1, s1, hx⟩ := IsLocalization.exists_mk'_eq pa.primeCompl x
            obtain ⟨r2, s2, hy⟩ := IsLocalization.exists_mk'_eq pa.primeCompl y
            rw [← hx, ← hy] at hxy ⊢
            have h1 : φa (IsLocalization.mk' Loc r1 s1) * s1.val.val = r1.val := by
              rw [← hφa_r s1.val, ← map_mul, mul_comm, IsLocalization.mk'_spec', hφa_r]
            have h2 : φa (IsLocalization.mk' Loc r2 s2) * s2.val.val = r2.val := by
              rw [← hφa_r s2.val, ← map_mul, mul_comm, IsLocalization.mk'_spec', hφa_r]
            have hprod : r2 * s1.val = r1 * s2.val := Subtype.ext (by
              calc r2.val * s1.val.val = φa (IsLocalization.mk' Loc r2 s2) * s2.val.val * s1.val.val := by rw [h2]
                _ = φa (IsLocalization.mk' Loc r1 s1) * s1.val.val * s2.val.val := by rw [hxy]; ring
                _ = r1.val * s2.val.val := by rw [h1])
            exact IsLocalization.mk'_eq_of_eq (by rw [mul_comm s1.val r2, mul_comm s2.val r1]; exact hprod)
          exact hϖ.ne_zero (hinj (by rw [map_zero]; exact hz))
        exact pow_lt_pow_right_of_lt_one₀ hpos hφa_ϖ hlt
      exact ha_gt.not_ge h_le_ab
    have hb_le_a : wb.valuation a.val ≤ wb.valuation b.val := by
      rw [← hφb_r a, ← hφb_r b, hua, hub, map_mul, map_mul, map_pow, map_pow,
        map_mul, map_mul, map_pow, map_pow, hφb_u, hφb_u, one_mul, one_mul]
      exact pow_le_pow_of_le_one zero_le hφb_ϖ.le hmb_le_ma
    exact h_lt_ab.not_ge hb_le_a
  exact le_antisymm (hsub w1 w2 hw1 hw2 h1 h2 heq) (hsub w2 w1 hw2 hw1 h2 h1 heq.symm)

private lemma irreducible_of_ord_one {K : Type*} [Field K] (w : ValuationSubring K)
    [IsDiscreteValuationRing w] [w.valuation.IsRankOneDiscrete]
    (π : Kˣ) (hπ : LB4Liuxiv.DiscreteValuationOrder.ord w.valuation π = 1) :
    let hmem : π.val ∈ w := (w.valuation_le_one_iff _).mp
      ((LB4Liuxiv.DiscreteValuationOrder.ord_pos_iff _ _).mp (by rw [hπ]; omega)).le
    Irreducible (⟨π.val, hmem⟩ : w) := by
  intro hmem
  have hmax : (⟨π.val, hmem⟩ : w) ∈ IsLocalRing.maximalIdeal w :=
    (w.valuation_lt_one_iff _).mpr ((LB4Liuxiv.DiscreteValuationOrder.ord_pos_iff _ _).mp (by rw [hπ]; omega))
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible w
  have hϖ_ne : ϖ.val ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hϖ_ord : LB4Liuxiv.DiscreteValuationOrder.ord w.valuation (Units.mk0 ϖ.val hϖ_ne) = 1 := by
    have hpos : 0 < LB4Liuxiv.DiscreteValuationOrder.ord w.valuation (Units.mk0 ϖ.val hϖ_ne) :=
      (LB4Liuxiv.DiscreteValuationOrder.ord_pos_iff _ _).mpr
        ((w.valuation_lt_one_iff ϖ).mp (hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ))
    have hle : LB4Liuxiv.DiscreteValuationOrder.ord w.valuation (Units.mk0 ϖ.val hϖ_ne) ≤ 1 := by
      have hq : (⟨π.val, hmem⟩ : w) ∈ Ideal.span {ϖ} := hϖ.maximalIdeal_eq ▸ hmax
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hq
      have hv := congrArg (fun x : w => w.valuation x.val) hc
      rw [show (ϖ * c).val = ϖ.val * c.val from rfl, map_mul] at hv
      have h1 : w.valuation π.val ≤ w.valuation ϖ.val := by
        rw [hv]; simpa using mul_le_mul_right ((w.valuation_le_one_iff _).mpr c.property) (w.valuation ϖ.val)
      by_contra hgt; push Not at hgt
      exact h1.not_gt (by
        rw [← LB4Liuxiv.DiscreteValuationOrder.pow_ord w.valuation π,
          show ϖ.val = (Units.mk0 ϖ.val hϖ_ne).val from rfl,
          ← LB4Liuxiv.DiscreteValuationOrder.pow_ord w.valuation (Units.mk0 ϖ.val hϖ_ne), hπ]
        exact zpow_lt_zpow_right_of_lt_one₀ (Units.zero_lt _)
          (Valuation.IsRankOneDiscrete.generator_lt_one w.valuation) hgt)
    omega
  have hu_mem : π.val / ϖ.val ∈ w := (w.valuation_le_one_iff _).mp (by
    rw [map_div₀, ← LB4Liuxiv.DiscreteValuationOrder.pow_ord w.valuation π,
      show ϖ.val = (Units.mk0 ϖ.val hϖ_ne).val from rfl,
      ← LB4Liuxiv.DiscreteValuationOrder.pow_ord w.valuation (Units.mk0 ϖ.val hϖ_ne),
      hπ, hϖ_ord, zpow_one, div_self (Units.ne_zero _)])
  have hu_inv : ϖ.val / π.val ∈ w := (w.valuation_le_one_iff _).mp (by
    rw [map_div₀, ← LB4Liuxiv.DiscreteValuationOrder.pow_ord w.valuation π,
      show ϖ.val = (Units.mk0 ϖ.val hϖ_ne).val from rfl,
      ← LB4Liuxiv.DiscreteValuationOrder.pow_ord w.valuation (Units.mk0 ϖ.val hϖ_ne),
      hπ, hϖ_ord, zpow_one, div_self (Units.ne_zero _)])
  have hunit : IsUnit (⟨π.val / ϖ.val, hu_mem⟩ : w) :=
    ⟨⟨⟨π.val / ϖ.val, hu_mem⟩, ⟨ϖ.val / π.val, hu_inv⟩,
      Subtype.ext (by change π.val / ϖ.val * (ϖ.val / π.val) = 1; field_simp [π.ne_zero, hϖ_ne]),
      Subtype.ext (by change ϖ.val / π.val * (π.val / ϖ.val) = 1; field_simp [π.ne_zero, hϖ_ne])⟩, rfl⟩
  have hEq : (⟨π.val, hmem⟩ : w) = ϖ * ⟨π.val / ϖ.val, hu_mem⟩ :=
    Subtype.ext (by change π.val = ϖ.val * (π.val / ϖ.val); field_simp [hϖ_ne])
  exact (show Associated ϖ ⟨π.val, hmem⟩ from ⟨hunit.unit, by rw [hunit.unit_spec]; exact hEq.symm⟩).irreducible hϖ

private lemma ord_map_eq_ramificationIdx_mul {F L : Type} [Field F] [Field L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    (v : ValuationSubring F) [IsDiscreteValuationRing v] [v.valuation.IsRankOneDiscrete]
    (w0 : ValuationSubring L) [IsDiscreteValuationRing w0] [w0.valuation.IsRankOneDiscrete]
    (hcomap0 : w0.comap (algebraMap F L) = v)
    (hle0 : (integralClosure v L).toSubring ≤ w0.toSubring)
    (p0 : Ideal (integralClosure v L)) [p0.IsPrime]
    (hp0_ne_bot : p0 ≠ ⊥)
    (hp0_over : p0.LiesOver (IsLocalRing.maximalIdeal v))
    (hp0_mem : ∀ x : integralClosure v L, x ∈ p0 ↔ w0.valuation x.val < 1) :
    ∀ y : Fˣ,
      LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation (Units.map (algebraMap F L).toMonoidHom y) =
      (p0.ramificationIdx v : ℤ) * LB4Liuxiv.DiscreteValuationOrder.ord v.valuation y := by
  let RL := integralClosure v L
  let mv : Ideal v := IsLocalRing.maximalIdeal v
  haveI : p0.LiesOver mv := hp0_over
  haveI : IsDedekindDomain RL := integralClosure.isDedekindDomain v F L
  haveI : IsDiscreteValuationRing (Localization.AtPrime p0) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain RL hp0_ne_bot _
  let incRL0 : RL →+* w0 :=
    { toFun := fun x => ⟨x.val, hle0 x.property⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hu_w0 : ∀ s : p0.primeCompl, IsUnit (incRL0 s.val) :=
    fun s => IsLocalRing.notMem_maximalIdeal.mp
      (fun hmem => s.property ((hp0_mem s.val).mpr ((w0.valuation_lt_one_iff _).mp hmem)))
  let φ : Localization.AtPrime p0 →+* w0 := IsLocalization.lift (M := p0.primeCompl) (g := incRL0) hu_w0
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun a b hab => ?_, fun y =>
      lift_loc_surjective v w0 hle0 p0 hp0_ne_bot hp0_mem incRL0 (fun _ => rfl) hu_w0 y⟩
    obtain ⟨x1, s1, rfl⟩ := IsLocalization.exists_mk'_eq p0.primeCompl a
    obtain ⟨x2, s2, rfl⟩ := IsLocalization.exists_mk'_eq p0.primeCompl b
    have hm : ∀ (x : RL) (s : p0.primeCompl), (φ (IsLocalization.mk' _ x s)).val * s.val.val = x.val :=
      fun x s => by
        have h1 := congrArg (fun z : Localization.AtPrime p0 => (φ z).val)
          (IsLocalization.mk'_spec' (Localization.AtPrime p0) x s)
        rw [map_mul, Subring.coe_mul] at h1
        change (φ (algebraMap RL _ s.val)).val * (φ (IsLocalization.mk' _ x s)).val =
          (φ (algebraMap RL _ x)).val at h1
        rw [IsLocalization.lift_eq, IsLocalization.lift_eq] at h1
        rw [mul_comm]; exact h1
    have hprod : x2 * s1.val = x1 * s2.val := Subtype.ext (by
      have h1 := congrArg Subtype.val hab
      calc x2.val * s1.val.val = (φ (IsLocalization.mk' _ x2 s2)).val * s2.val.val * s1.val.val := by rw [hm]
        _ = (φ (IsLocalization.mk' _ x1 s1)).val * s1.val.val * s2.val.val := by rw [h1]; ring
        _ = x1.val * s2.val.val := by rw [hm])
    exact IsLocalization.mk'_eq_of_eq (by rw [mul_comm s1.val x2, mul_comm s2.val x1]; exact hprod)
  let eqv : Localization.AtPrime p0 ≃+* w0 := RingEquiv.ofBijective φ hφ_bij
  let incVW : v →+* w0 :=
    { toFun := fun c => ⟨algebraMap F L c.val, by
        change c.val ∈ w0.comap (algebraMap F L); rw [hcomap0]; exact c.property⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _) }
  letI : Algebra v w0 := incVW.toAlgebra
  obtain ⟨πF, hπF⟩ := LB4Liuxiv.DiscreteValuationOrder.exists_order_one v.valuation
  obtain ⟨πL, hπL⟩ := LB4Liuxiv.DiscreteValuationOrder.exists_order_one w0.valuation
  have hπF_mem : πF.val ∈ v := (v.valuation_le_one_iff _).mp
    ((LB4Liuxiv.DiscreteValuationOrder.ord_pos_iff _ _).mp (by rw [hπF]; omega)).le
  have hπF_max : (⟨πF.val, hπF_mem⟩ : v) ∈ mv :=
    (v.valuation_lt_one_iff _).mpr ((LB4Liuxiv.DiscreteValuationOrder.ord_pos_iff _ _).mp (by rw [hπF]; omega))
  have hπF_irr : Irreducible (⟨πF.val, hπF_mem⟩ : v) := irreducible_of_ord_one v πF hπF
  have hπL_mem : πL.val ∈ w0 := (w0.valuation_le_one_iff _).mp
    ((LB4Liuxiv.DiscreteValuationOrder.ord_pos_iff _ _).mp (by rw [hπL]; omega)).le
  have hπL_irr : Irreducible (⟨πL.val, hπL_mem⟩ : w0) := irreducible_of_ord_one w0 πL hπL
  have hmv_eq : mv = Ideal.span {⟨πF.val, hπF_mem⟩} := hπF_irr.maximalIdeal_eq
  have hmw0_eq : IsLocalRing.maximalIdeal w0 = Ideal.span {⟨πL.val, hπL_mem⟩} := hπL_irr.maximalIdeal_eq
  have hπF_ord : LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation
      (Units.map (algebraMap F L).toMonoidHom πF) = (p0.ramificationIdx v : ℤ) := by
    let k0 : ℕ := (LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation (Units.map (algebraMap F L).toMonoidHom πF)).toNat
    have hk0_nonneg : 0 ≤ LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation (Units.map (algebraMap F L).toMonoidHom πF) := by
      have hmem_p : algebraMap v RL ⟨πF.val, hπF_mem⟩ ∈ p0 :=
        (SetLike.ext_iff.mp hp0_over.over ⟨πF.val, hπF_mem⟩).mp hπF_max
      have hw_lt : w0.valuation (algebraMap F L πF.val) < 1 :=
        (hp0_mem (algebraMap v RL ⟨πF.val, hπF_mem⟩)).mp hmem_p
      exact ((LB4Liuxiv.DiscreteValuationOrder.ord_pos_iff _ _).mpr hw_lt).le
    have hval_div : w0.valuation (algebraMap F L πF.val / πL.val ^ k0) = 1 := by
      have hk0_z : (k0 : ℤ) = LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation
          (Units.map (algebraMap F L).toMonoidHom πF) := Int.toNat_of_nonneg hk0_nonneg
      rw [map_div₀, map_pow,
        show w0.valuation (algebraMap F L πF.val) =
          (Valuation.IsRankOneDiscrete.generator w0.valuation : _) ^ (k0 : ℤ) by
            rw [hk0_z]
            exact (LB4Liuxiv.DiscreteValuationOrder.pow_ord w0.valuation
              (Units.map (algebraMap F L).toMonoidHom πF)).symm,
        show w0.valuation πL.val =
          (Valuation.IsRankOneDiscrete.generator w0.valuation : _) ^ (1 : ℤ) by
            rw [← hπL]; exact (LB4Liuxiv.DiscreteValuationOrder.pow_ord w0.valuation πL).symm,
        zpow_one, zpow_natCast, div_self (pow_ne_zero _ (Units.ne_zero _))]
    have hgen_pow : mv.map (algebraMap v w0) = (IsLocalRing.maximalIdeal w0) ^ k0 := by
      rw [hmv_eq, Ideal.map_span, Set.image_singleton, hmw0_eq, Ideal.span_singleton_pow]
      have h1 : algebraMap F L πF.val / πL.val ^ k0 ∈ w0 := (w0.valuation_le_one_iff _).mp hval_div.le
      have h2 : πL.val ^ k0 / algebraMap F L πF.val ∈ w0 :=
        (w0.valuation_le_one_iff _).mp (by
          rw [show πL.val ^ k0 / algebraMap F L πF.val = (algebraMap F L πF.val / πL.val ^ k0)⁻¹ from
            (inv_div _ _).symm, map_inv₀, hval_div, inv_one])
      have hπF_eq_pow : algebraMap v w0 ⟨πF.val, hπF_mem⟩ =
          ⟨πL.val, hπL_mem⟩ ^ k0 * ⟨algebraMap F L πF.val / πL.val ^ k0, h1⟩ :=
        Subtype.ext (by change algebraMap F L πF.val = πL.val ^ k0 * (algebraMap F L πF.val / πL.val ^ k0)
                        field_simp [pow_ne_zero k0 πL.ne_zero])
      have hunit : IsUnit (⟨algebraMap F L πF.val / πL.val ^ k0, h1⟩ : w0) :=
        ⟨⟨⟨_, h1⟩, ⟨_, h2⟩,
          Subtype.ext (by change algebraMap F L πF.val / πL.val ^ k0 * (πL.val ^ k0 / algebraMap F L πF.val) = 1
                          field_simp [(map_ne_zero _).mpr πF.ne_zero, pow_ne_zero k0 πL.ne_zero]),
          Subtype.ext (by change πL.val ^ k0 / algebraMap F L πF.val * (algebraMap F L πF.val / πL.val ^ k0) = 1
                          field_simp [(map_ne_zero _).mpr πF.ne_zero, pow_ne_zero k0 πL.ne_zero])⟩, rfl⟩
      rw [hπF_eq_pow]; exact Ideal.span_singleton_mul_right_unit hunit _
    have heqv_map : Ideal.map eqv.toRingHom (mv.map (algebraMap v (Localization.AtPrime p0))) =
        mv.map (algebraMap v w0) := by
      rw [Ideal.map_map]; congr 1; ext a
      change (φ (algebraMap RL (Localization.AtPrime p0) (algebraMap v RL a))).val =
        (algebraMap v w0 a).val
      rw [IsLocalization.lift_eq (M := p0.primeCompl) (g := incRL0) hu_w0]; rfl
    have hmax_map : Ideal.map eqv.toRingHom (IsLocalRing.maximalIdeal (Localization.AtPrime p0)) =
        IsLocalRing.maximalIdeal w0 :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.map_isMaximal_of_equiv eqv (p := IsLocalRing.maximalIdeal (Localization.AtPrime p0)))
    have hmap_loc : mv.map (algebraMap v (Localization.AtPrime p0)) =
        (IsLocalRing.maximalIdeal (Localization.AtPrime p0)) ^ k0 := by
      have h := Ideal.comap_map_of_bijective eqv.toRingHom eqv.bijective
        (I := mv.map (algebraMap v (Localization.AtPrime p0)))
      rw [← h, heqv_map, hgen_pow, ← hmax_map, ← Ideal.map_pow,
        Ideal.comap_map_of_bijective eqv.toRingHom eqv.bijective]
    have hk0_eq : p0.ramificationIdx v = k0 :=
      Ideal.IsDedekindDomain.ramificationIdx_eq_of_map_eq_pow mv p0 k0 hmap_loc
    rw [← Int.toNat_of_nonneg hk0_nonneg]; exact_mod_cast hk0_eq.symm
  intro y
  let m : ℤ := LB4Liuxiv.DiscreteValuationOrder.ord v.valuation y
  let u : Fˣ := y * πF⁻¹ ^ m
  have hu_ord : LB4Liuxiv.DiscreteValuationOrder.ord v.valuation u = 0 := by
    rw [LB4Liuxiv.DiscreteValuationOrder.ord_mul, LB4Liuxiv.DiscreteValuationOrder.ord_zpow,
      LB4Liuxiv.DiscreteValuationOrder.ord_inv, hπF]; omega
  have hu_w0 : LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation (Units.map (algebraMap F L).toMonoidHom u) = 0 := by
    have hle : w0.valuation (algebraMap F L u.val) ≤ 1 := (w0.valuation_le_one_iff _).mpr (by
      change u.val ∈ w0.comap (algebraMap F L); rw [hcomap0]
      exact (v.valuation_le_one_iff _).mp ((LB4Liuxiv.DiscreteValuationOrder.ord_nonneg_iff _ _).mp (by omega)))
    have hge : w0.valuation (algebraMap F L u⁻¹.val) ≤ 1 := (w0.valuation_le_one_iff _).mpr (by
      change u⁻¹.val ∈ w0.comap (algebraMap F L); rw [hcomap0]
      exact (v.valuation_le_one_iff _).mp ((LB4Liuxiv.DiscreteValuationOrder.ord_nonneg_iff _ _).mp (by
        rw [LB4Liuxiv.DiscreteValuationOrder.ord_inv]; omega)))
    have h1 := (LB4Liuxiv.DiscreteValuationOrder.ord_nonneg_iff w0.valuation (Units.map (algebraMap F L).toMonoidHom u)).mpr hle
    have h2 := (LB4Liuxiv.DiscreteValuationOrder.ord_nonneg_iff w0.valuation (Units.map (algebraMap F L).toMonoidHom u)⁻¹).mpr (by
      simpa [map_inv] using hge)
    rw [LB4Liuxiv.DiscreteValuationOrder.ord_inv] at h2; omega
  have hy_eq : y = u * πF ^ m := by dsimp [u]; group
  rw [hy_eq, map_mul, map_zpow, LB4Liuxiv.DiscreteValuationOrder.ord_mul,
    LB4Liuxiv.DiscreteValuationOrder.ord_zpow, hu_w0, hπF_ord, ← hy_eq]; ring

private lemma finrank_tower_eq
    {kF kL kV kW B : Type} [Field kF] [Field kL] [Field kV] [Field kW] [CommRing B]
    [Algebra kF kL] [Algebra kL kW] [Algebra kF kW] [IsScalarTower kF kL kW]
    [Algebra kV B] (fFV : kF →+* kV) (fVW : kV →+* kW)
    (hcomm : ∀ c : kF, algebraMap kF kW c = fVW (fFV c))
    (eW : B ≃+* kW)
    (he : ∀ (a : kV) (b : B), eW (algebraMap kV B a * b) = fVW a * eW b) :
    Module.finrank kF kL * Module.finrank kL kW =
      @Module.finrank kF kV _ _ fFV.toAlgebra.toModule * Module.finrank kV B := by
  letI : Algebra kF kV := fFV.toAlgebra
  letI : Algebra kV kW := fVW.toAlgebra
  haveI : IsScalarTower kF kV kW := IsScalarTower.of_algebraMap_eq hcomm
  have h1 := Module.finrank_mul_finrank kF kL kW
  have h2 := Module.finrank_mul_finrank kF kV kW
  let eWL : B ≃ₗ[kV] kW := LinearEquiv.ofBijective
    { toFun := eW, map_add' := map_add eW, map_smul' := fun a b => by
        rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def]
        exact he a b }
    eW.bijective
  rw [eWL.finrank_eq]; exact h1.trans h2.symm

open scoped Pointwise in
open Classical in
/-- Build the `IsGlobalFunctionField` structure on `L` and the finite field extension
`kF ↪ kL` of exact constant fields. -/
lemma galois_place_stats
    {F L kF kL : Type} [Field F] [Field L] [Field kF] [Field kL]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    [Algebra (RatFunc kF) F] [Algebra (RatFunc kL) L]
    [Algebra kF F] [Algebra kL L] [Algebra kF kL] [Algebra kF L]
    [IsScalarTower kF kL L] [IsScalarTower kF F L]
    (hkF : IsGlobalFunctionField kF F) (hkL : IsGlobalFunctionField kL L)
    (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
    [v.val.valuation.IsRankOneDiscrete]
    (w0 : ValuationSubring L) [IsDiscreteValuationRing w0]
    [w0.valuation.IsRankOneDiscrete]
    (hcomap0 : w0.comap (algebraMap F L) = v.val) :
    let dKL : ℕ := Module.finrank kF kL
    let w0P : GlobalFunctionFieldPlace kL L := placeEquiv hkL ⟨w0, inferInstance⟩
    let vP : GlobalFunctionFieldPlace kF F := placeEquiv hkF v
    ∃ (e_v f_v r_v : ℕ),
      0 < e_v ∧ 0 < f_v ∧ 0 < r_v ∧
      r_v * (e_v * f_v) = Fintype.card (L ≃ₐ[F] L) ∧
      (∀ g : L ≃ₐ[F] L,
        let wg := w0.comap g.toRingHom
        letI := (dvr_comap_algEquiv v.val w0 hcomap0 g).1
        (placeEquiv hkL ⟨wg, inferInstance⟩).valSubring.comap (algebraMap F L) = v.val) ∧
      (∀ w : GlobalFunctionFieldPlace kL L, w.valSubring.comap (algebraMap F L) = v.val →
        ∃ g : L ≃ₐ[F] L, w.valSubring = w0.comap g.toRingHom) ∧
      (∀ w : GlobalFunctionFieldPlace kL L, w.valSubring.comap (algebraMap F L) = v.val →
        (Finset.univ.filter fun g : L ≃ₐ[F] L => w0.comap g.toRingHom = w.valSubring).card = e_v * f_v) ∧
      (∀ y : Fˣ,
        LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation (Units.map (algebraMap F L).toMonoidHom y) =
        (e_v : ℤ) * LB4Liuxiv.DiscreteValuationOrder.ord v.val.valuation y) ∧
      (∀ w : GlobalFunctionFieldPlace kL L, w.valSubring.comap (algebraMap F L) = v.val →
        dKL * w.degree = f_v * vP.degree) := by
  classical
  haveI : Finite kF := hkF.1
  haveI : Finite kL := hkL.1
  haveI : FiniteDimensional kF kL := Module.Finite.of_finite
  let dKL : ℕ := Module.finrank kF kL
  let vP : GlobalFunctionFieldPlace kF F := placeEquiv hkF v
  letI : IsDiscreteValuationRing v.val := v.property
  let RL := integralClosure v.val L
  obtain ⟨hDed, hFin, hFree, hFrac, ⟨act, hsmul_val, hGal⟩⟩ := integralClosure_dvr_setup (F := F) (L := L) v.val
  letI : MulSemiringAction (L ≃ₐ[F] L) RL := act
  haveI : SMulCommClass (L ≃ₐ[F] L) v.val RL := ⟨fun g a x => Subtype.ext (by
    rw [hsmul_val, Algebra.smul_def, Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_mul, map_mul, hsmul_val]
    change g (algebraMap F L a.val) * g x.val = algebraMap F L a.val * g x.val
    rw [g.commutes])⟩
  haveI : IsGaloisGroup (L ≃ₐ[F] L) v.val RL := hGal
  haveI : Module.Flat v.val RL := inferInstance
  haveI : Finite (L ≃ₐ[F] L) := inferInstance
  let mv : Ideal v.val := IsLocalRing.maximalIdeal v.val
  haveI : mv.IsPrime := inferInstance
  haveI : mv.IsMaximal := inferInstance
  -- Define center map from valuation subrings w lying over v to mv.primesOver RL.
  let hle_of : ∀ w : ValuationSubring L, w.comap (algebraMap F L) = v.val → RL.toSubring ≤ w.toSubring :=
    fun w hw _ hx => integral_mem_valuationSubring v.val w (fun c hc => by rw [← hw] at hc; exact hc) hx
  let p_of : ∀ w : ValuationSubring L, w.comap (algebraMap F L) = v.val → mv.primesOver RL :=
    fun w hw =>
      let h := dvr_and_prime_of_comap (F := F) (L := L) v.val w hw
      ⟨Ideal.comap (Subring.inclusion (hle_of w hw)) (IsLocalRing.maximalIdeal w), h.2.1, h.2.2.2.1⟩
  have hp_mem : ∀ (w : ValuationSubring L) (hw : w.comap (algebraMap F L) = v.val) (x : RL),
      x ∈ (p_of w hw).val ↔ w.valuation x.val < 1 := fun w hw x =>
    (dvr_and_prime_of_comap (F := F) (L := L) v.val w hw).2.2.2.2 x
  have hp_inj : ∀ (w1 w2 : ValuationSubring L) (hw1 : w1.comap (algebraMap F L) = v.val)
      (hw2 : w2.comap (algebraMap F L) = v.val),
      (p_of w1 hw1).val = (p_of w2 hw2).val → w1 = w2 := fun w1 w2 hw1 hw2 hp_eq =>
    valSubring_eq_of_center_eq v.val w1 w2 hw1 hw2 (hle_of w1 hw1) (hle_of w2 hw2) hp_eq
  -- Action of Gal(L/F) on p_of matches comap g.toRingHom!
  have hsmul_p : ∀ (g : L ≃ₐ[F] L),
      (open scoped Pointwise in g • (p_of w0 hcomap0).val) =
        (p_of (w0.comap g⁻¹.toRingHom) (dvr_comap_algEquiv v.val w0 hcomap0 g⁻¹).2).val :=
    fun g => by
      open scoped Pointwise in
      ext x
      rw [hp_mem (w0.comap g⁻¹.toRingHom) (dvr_comap_algEquiv v.val w0 hcomap0 g⁻¹).2,
        Ideal.mem_pointwise_smul_iff_inv_smul_mem, hp_mem w0 hcomap0, hsmul_val]
      have hgx_w0 : g⁻¹ x.val ∈ w0 := by
        have h1 : (g⁻¹ • x).val ∈ RL.toSubring := (g⁻¹ • x).property
        rw [hsmul_val] at h1; exact hle_of w0 hcomap0 h1
      have hx_c : x.val ∈ w0.comap g⁻¹.toRingHom :=
        hle_of _ (dvr_comap_algEquiv v.val w0 hcomap0 g⁻¹).2 x.property
      rw [← w0.valuation_lt_one_iff ⟨g⁻¹ x.val, hgx_w0⟩,
        ← (w0.comap g⁻¹.toRingHom).valuation_lt_one_iff ⟨x.val, hx_c⟩,
        IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
        mem_nonunits_iff, mem_nonunits_iff]
      refine not_congr ⟨fun ⟨u, hu⟩ => ?_, fun ⟨u, hu⟩ => ?_⟩
      · have huv : u.val.val = g⁻¹ x.val := congrArg Subtype.val hu
        have hinv_mem : g u.inv.val ∈ w0.comap g⁻¹.toRingHom := by
          change g⁻¹ (g u.inv.val) ∈ w0
          change g.symm (g u.inv.val) ∈ w0
          rw [g.symm_apply_apply]; exact u.inv.property
        have h1 : g⁻¹ x.val * u.inv.val = 1 := by
          rw [← huv]; exact congrArg Subtype.val u.val_inv
        have h2 : u.inv.val * g⁻¹ x.val = 1 := by
          rw [← huv]; exact congrArg Subtype.val u.inv_val
        have h1' : x.val * g u.inv.val = 1 := by
          have := congrArg g h1; rw [map_mul, map_one] at this
          simpa [AlgEquiv.apply_symm_apply] using this
        have h2' : g u.inv.val * x.val = 1 := by
          have := congrArg g h2; rw [map_mul, map_one] at this
          simpa [AlgEquiv.apply_symm_apply] using this
        exact ⟨⟨⟨x.val, hx_c⟩, ⟨g u.inv.val, hinv_mem⟩, Subtype.ext h1', Subtype.ext h2'⟩, rfl⟩
      · have huv : u.val.val = x.val := congrArg Subtype.val hu
        have hinv_mem : g⁻¹ u.inv.val ∈ w0 := u.inv.property
        have h1 : x.val * u.inv.val = 1 := by
          rw [← huv]; exact congrArg Subtype.val u.val_inv
        have h2 : u.inv.val * x.val = 1 := by
          rw [← huv]; exact congrArg Subtype.val u.inv_val
        have h1' : g⁻¹ x.val * g⁻¹ u.inv.val = 1 := by
          change g.symm x.val * g.symm u.inv.val = 1
          have := congrArg g.symm h1; rw [map_mul, map_one] at this; exact this
        have h2' : g⁻¹ u.inv.val * g⁻¹ x.val = 1 := by
          change g.symm u.inv.val * g.symm x.val = 1
          have := congrArg g.symm h2; rw [map_mul, map_one] at this; exact this
        exact ⟨⟨⟨g⁻¹ x.val, hgx_w0⟩, ⟨g⁻¹ u.inv.val, hinv_mem⟩, Subtype.ext h1', Subtype.ext h2'⟩, rfl⟩
  let p0 : mv.primesOver RL := p_of w0 hcomap0
  haveI : p0.val.IsPrime := p0.property.1
  haveI : p0.val.LiesOver mv := p0.property.2
  let e_v : ℕ := p0.val.ramificationIdx v.val
  let f_v : ℕ := p0.val.inertiaDeg v.val
  haveI : Fintype (mv.primesOver RL) := (Algebra.QuasiFinite.finite_primesOver mv).fintype
  let r_v : ℕ := (mv.primesOver RL).ncard
  have he_pos : 0 < e_v := p0.val.ramificationIdx_pos v.val
  have hf_pos : 0 < f_v := p0.val.inertiaDeg_pos v.val
  have hr_pos : 0 < r_v := (Set.ncard_pos (Algebra.QuasiFinite.finite_primesOver mv)).mpr ⟨p0.val, p0.property⟩
  have hfund : r_v * (e_v * f_v) = Fintype.card (L ≃ₐ[F] L) := by
    have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn mv RL (L ≃ₐ[F] L)
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx mv p0 (L ≃ₐ[F] L),
      Ideal.inertiaDegIn_eq_inertiaDeg mv p0 (L ≃ₐ[F] L)] at h
    simpa [r_v, e_v, f_v, Nat.card_eq_fintype_card] using h
  -- Transitivity: every w over v equals w0.comap g.toRingHom for some g!
  have htrans : ∀ w : GlobalFunctionFieldPlace kL L, w.valSubring.comap (algebraMap F L) = v.val →
      ∃ g : L ≃ₐ[F] L, w.valSubring = w0.comap g.toRingHom := fun w hw => by
    haveI : (p_of w.valSubring hw).val.LiesOver mv := (p_of w.valSubring hw).property.2
    obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup mv p0.val (p_of w.valSubring hw).val (L ≃ₐ[F] L)
    refine ⟨g⁻¹, hp_inj w.valSubring (w0.comap g⁻¹.toRingHom) hw (dvr_comap_algEquiv v.val w0 hcomap0 g⁻¹).2 ?_⟩
    rw [← hsmul_p g]; exact hg.symm
  -- Fiber cardinality: |{g | w0.comap g.toRingHom = w}| = e_v * f_v!
  have hfib_card : ∀ w : GlobalFunctionFieldPlace kL L, w.valSubring.comap (algebraMap F L) = v.val →
      (Finset.univ.filter fun g : L ≃ₐ[F] L => w0.comap g.toRingHom = w.valSubring).card = e_v * f_v :=
    fun w hw => by
      open scoped Pointwise in
      let F_w : mv.primesOver RL → Finset (L ≃ₐ[F] L) := fun q =>
        Finset.univ.filter fun g : L ≃ₐ[F] L => g • p0.val = q.val
      have hcard_eq : ∀ q1 q2 : mv.primesOver RL, (F_w q1).card = (F_w q2).card := fun q1 q2 => by
        haveI : q1.val.LiesOver mv := q1.property.2
        haveI : q2.val.LiesOver mv := q2.property.2
        obtain ⟨h1, hh1⟩ := Ideal.exists_smul_eq_of_isGaloisGroup mv p0.val q1.val (L ≃ₐ[F] L)
        obtain ⟨h2, hh2⟩ := Ideal.exists_smul_eq_of_isGaloisGroup mv p0.val q2.val (L ≃ₐ[F] L)
        let τ := h2 * h1⁻¹
        have hτ : τ • q1.val = q2.val := by
          dsimp [τ]; rw [mul_smul, ← hh1, inv_smul_smul, hh2]
        exact Finset.card_bij (fun g _ => τ * g)
          (fun g hg => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [mul_smul, (Finset.mem_filter.mp hg).2, hτ]⟩)
          (fun _ _ _ _ h => mul_left_cancel h)
          (fun g hg => ⟨τ⁻¹ * g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [mul_smul, (Finset.mem_filter.mp hg).2, ← hτ, inv_smul_smul]⟩, mul_inv_cancel_left _ _⟩)
      have hsum : ∑ q : mv.primesOver RL, (F_w q).card = Fintype.card (L ≃ₐ[F] L) := by
        rw [← Finset.card_biUnion]
        · have huniv : Finset.univ.biUnion F_w = Finset.univ := by
            ext g; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, F_w, Finset.mem_filter, iff_true]
            exact ⟨⟨g • p0.val, by
              have hmem : g • p0.val ∈ mv.primesOver RL := by
                haveI := p0.property.1; haveI := p0.property.2
                refine ⟨inferInstance, ⟨?_⟩⟩
                ext a; rw [Ideal.mem_comap]
                refine Iff.symm ?_
                change algebraMap v.val RL a ∈ g • p0.val ↔ a ∈ mv
                rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
                have hfix : g⁻¹ • algebraMap v.val RL a = algebraMap v.val RL a := by
                  ext; rw [hsmul_val]; change g⁻¹ (algebraMap F L a.val) = algebraMap F L a.val
                  exact g⁻¹.commutes a.val
                rw [hfix]
                exact (Ideal.ext_iff.mp p0.property.2.over a).symm
              exact hmem⟩, rfl⟩
          rw [huniv, Finset.card_univ]
        · intro q1 _ q2 _ hne
          refine Finset.disjoint_left.mpr fun g h1 h2 => hne (Subtype.ext ?_)
          exact (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
      have hcard_q : ∀ q : mv.primesOver RL, r_v * (F_w q).card = r_v * (e_v * f_v) := fun q => by
        rw [hfund, ← hsum]
        calc r_v * (F_w q).card = Fintype.card (mv.primesOver RL) * (F_w q).card := by
              rw [show r_v = (mv.primesOver RL).ncard from rfl, ← Set.fintypeCard_eq_ncard]
          _ = ∑ _ : mv.primesOver RL, (F_w q).card := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          _ = ∑ q' : mv.primesOver RL, (F_w q').card := Finset.sum_congr rfl fun q' _ => hcard_eq q q'
      have hqw_card : (F_w (p_of w.valSubring hw)).card = e_v * f_v :=
        Nat.eq_of_mul_eq_mul_left hr_pos (hcard_q _)
      rw [← hqw_card]
      refine Finset.card_bij (fun g _ => g⁻¹) ?_ (fun _ _ _ _ h => inv_injective h) ?_
      · intro g hg
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hsmul_p g⁻¹]; simp only [inv_inv]
        have hg_eq : w0.comap g.toRingHom = w.valSubring := (Finset.mem_filter.mp hg).2
        ext x
        rw [hp_mem (w0.comap g.toRingHom) (dvr_comap_algEquiv v.val w0 hcomap0 g).2,
          hp_mem w.valSubring hw, hg_eq]
      · intro g hg
        refine ⟨g⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_inv g⟩
        have hg_eq : g • p0.val = (p_of w.valSubring hw).val := (Finset.mem_filter.mp hg).2
        rw [hsmul_p g] at hg_eq
        exact hp_inj _ _ (dvr_comap_algEquiv v.val w0 hcomap0 g⁻¹).2 hw hg_eq
  -- Ramification: ord w0 (algebraMap F L y) = e_v * ord v y!
  have hord_map : ∀ y : Fˣ,
      LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation (Units.map (algebraMap F L).toMonoidHom y) =
      (e_v : ℤ) * LB4Liuxiv.DiscreteValuationOrder.ord v.val.valuation y :=
    ord_map_eq_ramificationIdx_mul v.val w0 hcomap0 (hle_of w0 hcomap0) p0.val
      (dvr_and_prime_of_comap (F := F) (L := L) v.val w0 hcomap0).2.2.1
      p0.property.2 (hp_mem w0 hcomap0)
  -- Residue degree: dKL * w.degree = f_v * vP.degree!
  have hdeg_eq : ∀ w : GlobalFunctionFieldPlace kL L, w.valSubring.comap (algebraMap F L) = v.val →
      dKL * w.degree = f_v * vP.degree := fun w hw => by
    let pw := p_of w.valSubring hw
    haveI : pw.val.LiesOver mv := pw.property.2
    have hf_pw : pw.val.inertiaDeg v.val = f_v :=
      Ideal.inertiaDeg_eq_of_isGaloisGroup mv pw.val p0.val (L ≃ₐ[F] L)
    -- Show RL / pw ≃ w.residueField as v.residueField-algebras!
    let incRLw : RL →+* w.valSubring :=
      { toFun := fun x => ⟨x.val, hle_of w.valSubring hw x.property⟩
        map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hu_w : ∀ s : pw.val.primeCompl, IsUnit (incRLw s.val) :=
      fun s => IsLocalRing.notMem_maximalIdeal.mp s.property
    let φ : Localization.AtPrime pw.val →+* w.valSubring := IsLocalization.lift (M := pw.val.primeCompl) (g := incRLw) hu_w
    let res_RL : RL →+* w.residueField := (IsLocalRing.residue w.valSubring).comp (Subring.inclusion (hle_of w.valSubring hw))
    have hker : RingHom.ker res_RL = pw.val := by
      ext x; exact Ideal.Quotient.eq_zero_iff_mem
    have hres_surj : Function.Surjective res_RL :=
      surjective_residue_of_comap v.val w.valSubring hw
    -- Use tower law on kF ⊆ kL ⊆ w.residueField and kF ⊆ vP.residueField ⊆ w.residueField!
    let incVW : v.val →+* w.valSubring :=
      { toFun := fun c => ⟨algebraMap F L c.val, by
          change c.val ∈ w.valSubring.comap (algebraMap F L); rw [hw]; exact c.property⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ _ _) }
    have hmv_le : mv ≤ Ideal.comap incVW (IsLocalRing.maximalIdeal w.valSubring) := fun c hc => by
      have h1 : algebraMap v.val RL c ∈ pw.val := (Ideal.ext_iff.mp pw.property.2.over c).mp hc
      exact h1
    let fVW : (v.val ⧸ mv) →+* w.residueField :=
      Ideal.Quotient.lift mv ((IsLocalRing.residue w.valSubring).comp incVW)
        (fun c hc => Ideal.Quotient.eq_zero_iff_mem.mpr (hmv_le hc))
    let fFV : kF →+* (v.val ⧸ mv) :=
      (IsLocalRing.residue v.val).comp (show kF →+* v.val from
        { toFun := fun c => ⟨algebraMap kF F c, by
            letI : Fintype kF := Fintype.ofFinite kF
            exact (v.val.valuation_le_one_iff _).mp (by
              rcases eq_or_ne c 0 with rfl | hc0
              · rw [map_zero, map_zero]; exact zero_le
              · have hpow : c ^ (Fintype.card kF - 1) = 1 := FiniteField.pow_card_sub_one_eq_one c hc0
                have hpos : 0 < Fintype.card kF - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
                by_contra hgt; push Not at hgt
                have hlt1 : (1 : v.val.ValueGroup) < v.val.valuation (algebraMap kF F c) ^ (Fintype.card kF - 1) :=
                  one_lt_pow₀ hgt hpos.ne'
                rw [← map_pow, ← map_pow, hpow, map_one, map_one] at hlt1
                exact lt_irrefl _ hlt1)⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun a b => Subtype.ext (map_add _ _ _) })
    haveI : IsScalarTower kF kL w.residueField :=
      IsScalarTower.of_algebraMap_eq fun c => by
        change IsLocalRing.residue w.valSubring ⟨algebraMap kF L c, _⟩ =
          IsLocalRing.residue w.valSubring ⟨algebraMap kL L (algebraMap kF kL c), _⟩
        congr 1; exact Subtype.ext (IsScalarTower.algebraMap_apply kF kL L c)
    let eW : (RL ⧸ pw.val) ≃+* w.residueField :=
      (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hres_surj)
    haveI : pw.val.IsMaximal :=
      (Ideal.Quotient.maximal_ideal_iff_isField_quotient pw.val).mpr
        (eW.toMulEquiv.isField (Field.toIsField w.residueField))
    letI : Field (v.val ⧸ mv) := Ideal.Quotient.field mv
    have htot := finrank_tower_eq (kF := kF) (kL := kL) (kV := v.val ⧸ mv) (kW := w.residueField)
      (B := RL ⧸ pw.val) (fFV := fFV) (fVW := fVW)
      (fun c => by
        dsimp only [fFV, fVW]
        change IsLocalRing.residue w.valSubring ⟨algebraMap kF L c, _⟩ =
          IsLocalRing.residue w.valSubring ⟨algebraMap F L (algebraMap kF F c), _⟩
        congr 1; exact Subtype.ext (IsScalarTower.algebraMap_apply kF F L c))
      eW
      (fun a b => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
        dsimp only [fVW]
        rw [show (algebraMap (v.val ⧸ mv) (RL ⧸ pw.val) (Ideal.Quotient.mk mv x) *
            Ideal.Quotient.mk pw.val y) = Ideal.Quotient.mk pw.val (algebraMap v.val RL x * y) from rfl]
        change res_RL (algebraMap v.val RL x * y) =
          IsLocalRing.residue w.valSubring (incVW x) * res_RL y
        rw [map_mul]; rfl)
    rw [← Ideal.inertiaDeg_eq_of_isMaximal mv pw.val, hf_pw] at htot
    rw [mul_comm f_v vP.degree]
    have hdeg_v : @Module.finrank kF (v.val ⧸ mv) _ _ fFV.toAlgebra.toModule = vP.degree := by
      have hA : fFV.toAlgebra = (inferInstance : Algebra kF vP.residueField) :=
        Algebra.algebra_ext _ _ fun c => rfl
      change @Module.finrank kF vP.residueField _ _ fFV.toAlgebra.toModule =
        Module.finrank kF vP.residueField
      rw [hA]
      rfl
    exact htot.trans (congrArg (· * f_v) hdeg_v)
  exact ⟨e_v, f_v, r_v, he_pos, hf_pos, hr_pos, hfund,
    fun g => (dvr_comap_algEquiv v.val w0 hcomap0 g).2,
    htrans, hfib_card, hord_map, hdeg_eq⟩

end GaloisPlaces

end ICCDL
