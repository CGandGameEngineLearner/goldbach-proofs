import Mathlib
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.Picard
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.Equations
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.CentralCharts
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.GlobalDegrees
import Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity.Degree
import Conjectures.LanglandsBridges.V4CuspidalSupportTraceInduction.Support.Roots

-- From wgyhm, Goldbach 5ab07982a0, Apache-2.0. Relocated support module for this proof.
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from the verified Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.LocalIdeles.
   The root and tangent-space arguments here use the common SatakeData interface. -/

noncomputable section
namespace ICCDL
open scoped IntermediateField
open Liuxiv Liuxiv.FunctionFieldIdeleDivisor Liuxiv.FunctionFieldPrincipalDegree

section IntermediateFieldFF

/-- An element integral over a valuation subring `v` of `F` lies in any valuation subring `w` of
`L` dominating `v` (i.e. `v.toSubring ≤ w.toSubring.comap (algebraMap F L)`). -/
lemma integral_mem_valuationSubring {F L : Type*} [Field F] [Field L] [Algebra F L]
    (v : ValuationSubring F) (w : ValuationSubring L)
    (hdom : v.toSubring ≤ w.toSubring.comap (algebraMap F L))
    {x : L} (hx : IsIntegral v x) : x ∈ w := by
  by_contra hnot
  have hgt : 1 < w.valuation x := by
    by_contra hle; push Not at hle; exact hnot ((w.valuation_le_one_iff x).mp hle)
  obtain ⟨q, hmon, hev⟩ := hx
  let d := q.natDegree
  have hd_pos : 0 < d := by
    by_contra hd0; push Not at hd0
    have hq1 : q = 1 := by
      have h0 : q.natDegree = 0 := Nat.le_zero.mp hd0
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      have hlc : q.coeff 0 = 1 := by simpa [Polynomial.leadingCoeff, h0] using hmon.leadingCoeff
      simp [hlc]
    rw [hq1, Polynomial.eval₂_one] at hev; exact one_ne_zero hev
  have hlead : x ^ d = -(∑ i ∈ Finset.range d, algebraMap F L (q.coeff i).val * x ^ i) := by
    apply eq_neg_of_add_eq_zero_left
    have hsum : Polynomial.eval₂ (algebraMap v L) x q =
        ∑ i ∈ Finset.range (d + 1), algebraMap F L (q.coeff i).val * x ^ i := by
      rw [Polynomial.eval₂_eq_sum_range]; rfl
    rw [hsum, Finset.sum_range_succ, add_comm] at hev
    have hlc : q.coeff d = 1 := hmon.coeff_natDegree
    simpa [hlc] using hev
  have hlt : w.valuation (x ^ d) < w.valuation (x ^ d) := by
    calc w.valuation (x ^ d)
        = w.valuation (∑ i ∈ Finset.range d, algebraMap F L (q.coeff i).val * x ^ i) := by
          rw [hlead, Valuation.map_neg]
      _ ≤ Finset.sup' (Finset.range d) (Finset.nonempty_range_iff.mpr hd_pos.ne')
            (fun i => w.valuation (algebraMap F L (q.coeff i).val * x ^ i)) := by
          have hfin : ∀ (s : Finset ℕ) (hs : s.Nonempty) (f : ℕ → L),
              w.valuation (∑ i ∈ s, f i) ≤ s.sup' hs (fun i => w.valuation (f i)) := by
            intro s hs f
            induction s using Finset.cons_induction with
            | empty => exact absurd hs Finset.not_nonempty_empty
            | @cons a s ha ih =>
              rw [Finset.sum_cons]
              by_cases hs' : s.Nonempty
              · rw [Finset.sup'_cons hs']
                exact (w.valuation.map_add _ _).trans (max_le_max_left _ (ih hs'))
              · have he := Finset.not_nonempty_iff_eq_empty.mp hs'
                subst he; simp
          exact hfin _ _ _
      _ < w.valuation (x ^ d) := by
          rw [Finset.sup'_lt_iff]
          intro i hi
          have hid : i < d := Finset.mem_range.mp hi
          have hcoeff : w.valuation (algebraMap F L (q.coeff i).val) ≤ 1 :=
            (w.valuation_le_one_iff _).mpr (hdom (q.coeff i).property)
          have hxi_lt : w.valuation x ^ i < w.valuation x ^ d :=
            pow_lt_pow_right₀ hgt hid
          rw [map_mul, map_pow, map_pow]
          calc w.valuation (algebraMap F L (q.coeff i).val) * w.valuation x ^ i
              ≤ 1 * w.valuation x ^ i := mul_le_mul_left hcoeff _
            _ = w.valuation x ^ i := one_mul _
            _ < w.valuation x ^ d := hxi_lt
  exact lt_irrefl _ hlt

/-- The integral closure `R_L` of a DVR `v` of `F` in a finite Galois extension `L/F` is a
finite, flat (free) Dedekind domain with fraction field `L` and `IsGaloisGroup Gal(L/F) v R_L`. -/
lemma integralClosure_dvr_setup {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (v : ValuationSubring F) [IsDiscreteValuationRing v] :
    let RL := integralClosure v L
    IsDedekindDomain RL ∧ Module.Finite v RL ∧ Module.Free v RL ∧ IsFractionRing RL L ∧
    (∃ (_ : MulSemiringAction (L ≃ₐ[F] L) RL),
      (∀ (g : L ≃ₐ[F] L) (x : RL), (g • x).val = g x.val) ∧
      IsGaloisGroup (L ≃ₐ[F] L) v RL) := by
  intro RL
  have : IsDedekindDomain v := inferInstance
  have : IsDedekindDomain RL := integralClosure.isDedekindDomain v F L
  have : IsIntegralClosure RL v L := inferInstance
  have : Module.Finite v RL := IsIntegralClosure.finite v F L RL
  have : Module.IsTorsionFree v RL := inferInstance
  have : Module.Free v RL := IsIntegralClosure.module_free v F L RL
  have : IsFractionRing RL L := integralClosure.isFractionRing_of_finite_extension F L
  let act : MulSemiringAction (L ≃ₐ[F] L) RL :=
    { smul := fun g x => ⟨g x.val, x.property.map (g.restrictScalars v).toAlgHom⟩
      one_smul := fun x => Subtype.ext (AlgEquiv.one_apply x.val)
      mul_smul := fun g h x => Subtype.ext (AlgEquiv.mul_apply g h x.val)
      smul_zero := fun g => Subtype.ext (map_zero g)
      smul_add := fun g x y => Subtype.ext (map_add g x.val y.val)
      smul_one := fun g => Subtype.ext (map_one g)
      smul_mul := fun g x y => Subtype.ext (map_mul g x.val y.val) }
  letI : MulSemiringAction (L ≃ₐ[F] L) RL := act
  have hsmul_val : ∀ (g : L ≃ₐ[F] L) (x : RL), (g • x).val = g x.val := fun _ _ => rfl
  have : SMulCommClass (L ≃ₐ[F] L) v RL := ⟨fun g a x => Subtype.ext (by
    rw [hsmul_val, Algebra.smul_def, Algebra.smul_def, Subalgebra.coe_mul, map_mul]
    change g (algebraMap F L a.val) * g x.val = algebraMap F L a.val * g x.val
    rw [g.commutes])⟩
  have hgal_KL : IsGaloisGroup (L ≃ₐ[F] L) F L := inferInstance
  have : IsIntegrallyClosed v := inferInstance
  have : Algebra.IsIntegral v RL := inferInstance
  have hgal_AB : IsGaloisGroup (L ≃ₐ[F] L) v RL :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[F] L) v RL F L
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, ⟨act, hsmul_val, hgal_AB⟩⟩

lemma lift_loc_surjective {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (v : ValuationSubring F) [IsDiscreteValuationRing v]
    (w : ValuationSubring L)
    (hle : (integralClosure v L).toSubring ≤ w.toSubring)
    (p_w : Ideal (integralClosure v L)) [p_w.IsPrime]
    (hp_ne_bot : p_w ≠ ⊥)
    (hp_mem : ∀ x : integralClosure v L, x ∈ p_w ↔ w.valuation x.val < 1)
    (incRL : integralClosure v L →+* w)
    (hinc : ∀ x, (incRL x).val = x.val)
    (hunit_w : ∀ s : p_w.primeCompl, IsUnit (incRL s.val)) :
    Function.Surjective (IsLocalization.lift (S := Localization.AtPrime p_w) (M := p_w.primeCompl)
      (g := incRL) hunit_w) := by
  let RL := integralClosure v L
  let Loc := Localization.AtPrime p_w
  obtain ⟨_, _, _, hFrac, _⟩ := integralClosure_dvr_setup (F := F) (L := L) v
  have : IsDedekindDomain RL := integralClosure.isDedekindDomain v F L
  have : IsDiscreteValuationRing Loc :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain RL hp_ne_bot _
  let φ : Loc →+* w := IsLocalization.lift (M := p_w.primeCompl) (g := incRL) hunit_w
  let ψ : Loc →+* L := w.subtype.comp φ
  have hψ_alg : ∀ x : RL, ψ (algebraMap RL Loc x) = x.val := fun x => by
    change (φ (algebraMap RL Loc x)).val = x.val
    rw [IsLocalization.lift_eq, hinc]
  intro y
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := RL) y.val
  have hb_ne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  by_cases hbp : b ∈ p_w
  · rcases eq_or_ne a 0 with rfl | ha_ne
    · exact ⟨0, Subtype.ext (by rw [map_zero]; simpa using hab)⟩
    · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Loc
      have haL : algebraMap RL Loc a ≠ 0 := fun h0 =>
        ha_ne (IsLocalization.injective Loc p_w.primeCompl_le_nonZeroDivisors (by simpa using h0))
      have hbL : algebraMap RL Loc b ≠ 0 := fun h0 =>
        hb_ne (IsLocalization.injective Loc p_w.primeCompl_le_nonZeroDivisors (by simpa using h0))
      obtain ⟨ma, ua, hua⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible haL hϖ
      obtain ⟨mb, ub, hub⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hbL hϖ
      have hϖ_lt : w.valuation (ψ ϖ) < 1 := by
        obtain ⟨c, s, hcs⟩ := IsLocalization.exists_mk'_eq p_w.primeCompl ϖ
        have hcp : c ∈ p_w := (IsLocalization.AtPrime.to_map_mem_maximal_iff Loc p_w c).mp (by
          have : algebraMap RL Loc c = ϖ * algebraMap RL Loc s.val := by
            rw [← hcs, mul_comm, IsLocalization.mk'_spec']
          rw [this]; exact Ideal.mul_mem_right _ _ (hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ))
        have hvs : w.valuation s.val.val = 1 := by
          have hle1 : w.valuation s.val.val ≤ 1 := (w.valuation_le_one_iff _).mpr (hle s.val.property)
          have hu := hunit_w s
          have hinv := (w.valuation_le_one_iff _).mpr hu.unit.inv.property
          have heq : (hu.unit.inv.val : L) * s.val.val = 1 := by
            have h1 : (hu.unit.inv * hu.unit.val).val = (1 : w).val := congrArg Subtype.val hu.unit.inv_val
            rw [hu.unit_spec] at h1
            change (hu.unit.inv.val : L) * (incRL s.val).val = 1 at h1
            rwa [hinc] at h1
          have hpos : 0 < w.valuation s.val.val := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr
            fun h0 => by rw [h0, mul_zero] at heq; exact zero_ne_one heq)
          exact le_antisymm hle1 ((inv_le_one₀ hpos).mp (by rwa [eq_inv_of_mul_eq_one_left heq, map_inv₀] at hinv))
        have hmul : ψ ϖ * s.val.val = c.val := by
          rw [← hψ_alg s.val, ← map_mul, ← hcs, mul_comm, IsLocalization.mk'_spec', hψ_alg]
        have := congrArg w.valuation hmul; rw [map_mul, hvs, mul_one] at this
        rw [this]; exact (hp_mem c).mp hcp
      have hu_le : ∀ u : Locˣ, w.valuation (ψ u.val) = 1 := fun u => by
        have hle1 : w.valuation (ψ u.val) ≤ 1 := (w.valuation_le_one_iff _).mpr (φ u.val).property
        have hle2 : w.valuation (ψ u.inv) ≤ 1 := (w.valuation_le_one_iff _).mpr (φ u.inv).property
        have hmul1 : ψ u.val * ψ u.inv = 1 := by rw [← map_mul, u.val_inv, map_one]
        have hpos : 0 < w.valuation (ψ u.val) :=
          zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr fun h0 => by rw [h0, zero_mul] at hmul1; exact zero_ne_one hmul1)
        exact le_antisymm hle1 ((inv_le_one₀ hpos).mp (by rwa [eq_inv_of_mul_eq_one_right hmul1, map_inv₀] at hle2))
      have hmb_le : mb ≤ ma := by
        by_contra hlt; push Not at hlt
        let r_inv : Loc := (ub * ua⁻¹).val * ϖ ^ (mb - ma)
        have hr_lt : w.valuation (ψ r_inv) < 1 := by
          dsimp [r_inv]; rw [map_mul, map_pow, map_mul, map_pow, ← Units.val_mul, hu_le (ub * ua⁻¹), one_mul]
          exact pow_lt_one₀ zero_le hϖ_lt (by omega)
        have hr_eq : ψ r_inv * a.val = b.val := by
          rw [← hψ_alg a, ← map_mul]
          have : r_inv * algebraMap RL Loc a = algebraMap RL Loc b := by
            rw [hua, hub]; dsimp [r_inv]
            calc (ub * ua⁻¹).val * ϖ ^ (mb - ma) * (ua.val * ϖ ^ ma)
                = (ub * (ua⁻¹ * ua)).val * (ϖ ^ (mb - ma) * ϖ ^ ma) := by simp only [Units.val_mul]; ring
              _ = ub.val * ϖ ^ mb := by rw [inv_mul_cancel, mul_one, ← pow_add, Nat.sub_add_cancel hlt.le]
          rw [this, hψ_alg]
        have hprod : ψ r_inv * y.val = 1 :=
          mul_right_cancel₀ (show b.val ≠ 0 from fun h0 => hb_ne (Subtype.ext h0)) (by
            have hdiv_ab : y.val * b.val = a.val := by
              rw [← hab]; exact div_mul_cancel₀ a.val (fun h0 => hb_ne (Subtype.ext h0))
            rw [mul_assoc, hdiv_ab, hr_eq, one_mul])
        have hv := congrArg w.valuation hprod; rw [map_mul, map_one] at hv
        exact (lt_of_le_of_lt (mul_le_mul_right ((w.valuation_le_one_iff _).mpr y.property) _)
          (by simpa using hr_lt)).ne hv
      refine ⟨(ua * ub⁻¹).val * ϖ ^ (ma - mb), Subtype.ext ?_⟩
      apply mul_right_cancel₀ (show b.val ≠ 0 from fun h0 => hb_ne (Subtype.ext h0))
      have h1 : ((ua * ub⁻¹).val * ϖ ^ (ma - mb)) * algebraMap RL Loc b = algebraMap RL Loc a := by
        rw [hua, hub]
        calc (ua * ub⁻¹).val * ϖ ^ (ma - mb) * (ub.val * ϖ ^ mb)
            = (ua * (ub⁻¹ * ub)).val * (ϖ ^ (ma - mb) * ϖ ^ mb) := by simp only [Units.val_mul]; ring
          _ = ua.val * ϖ ^ ma := by rw [inv_mul_cancel, mul_one, ← pow_add, Nat.sub_add_cancel hmb_le]
      have hdiv_ab : y.val * b.val = a.val := by
        rw [← hab]; exact div_mul_cancel₀ a.val (fun h0 => hb_ne (Subtype.ext h0))
      calc ψ ((ua * ub⁻¹).val * ϖ ^ (ma - mb)) * b.val
          = ψ ((ua * ub⁻¹).val * ϖ ^ (ma - mb)) * ψ (algebraMap RL Loc b) := by rw [hψ_alg b]
        _ = ψ (((ua * ub⁻¹).val * ϖ ^ (ma - mb)) * algebraMap RL Loc b) := (map_mul ψ _ _).symm
        _ = a.val := by rw [h1, hψ_alg a]
        _ = y.val * b.val := hdiv_ab.symm
  · let sb : p_w.primeCompl := ⟨b, hbp⟩
    refine ⟨IsLocalization.mk' _ a sb, Subtype.ext ?_⟩
    change ψ (IsLocalization.mk' _ a sb) = y.val
    apply mul_right_cancel₀ (show b.val ≠ 0 from fun h0 => hb_ne (Subtype.ext h0))
    have hdiv_ab : y.val * b.val = a.val := by
      rw [← hab]; exact div_mul_cancel₀ a.val (fun h0 => hb_ne (Subtype.ext h0))
    calc ψ (IsLocalization.mk' _ a sb) * b.val
        = ψ (IsLocalization.mk' _ a sb) * ψ (algebraMap RL Loc b) := by rw [hψ_alg b]
      _ = ψ (algebraMap RL Loc b * IsLocalization.mk' _ a sb) := by rw [← map_mul, mul_comm]
      _ = a.val := by rw [IsLocalization.mk'_spec' _ a sb, hψ_alg a]
      _ = y.val * b.val := hdiv_ab.symm

/-- For any valuation subring `w` of `L` dominating a DVR `v` of `F` (`w.comap (algebraMap F L) = v`),
its center `p_w` in `RL := integralClosure v L` is a nonzero prime ideal lying over `maximalIdeal v`,
and `Localization.AtPrime p_w ≃+* w`, so `w` is a DVR. -/
lemma dvr_and_prime_of_comap {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (v : ValuationSubring F) [IsDiscreteValuationRing v]
    (w : ValuationSubring L) (hcomap : w.comap (algebraMap F L) = v) :
    let RL := integralClosure v L
    have hle : RL.toSubring ≤ w.toSubring := fun _ hx =>
      integral_mem_valuationSubring v w (fun c hc => by rw [← hcomap] at hc; exact hc) hx
    let p_w : Ideal RL := Ideal.comap (Subring.inclusion hle) (IsLocalRing.maximalIdeal w)
    IsDiscreteValuationRing w ∧ p_w.IsPrime ∧ p_w ≠ ⊥ ∧
    p_w.LiesOver (IsLocalRing.maximalIdeal v) ∧
    (∀ x : RL, x ∈ p_w ↔ w.valuation x.val < 1) := by
  intro RL hle p_w
  obtain ⟨hDed, _, _, hFrac, _⟩ := integralClosure_dvr_setup (F := F) (L := L) v
  have hp_prime : p_w.IsPrime := Ideal.IsPrime.comap _
  have hp_mem : ∀ x : RL, x ∈ p_w ↔ w.valuation x.val < 1 := fun x =>
    w.valuation_lt_one_iff ⟨x.val, hle x.property⟩
  have hp_over : p_w.LiesOver (IsLocalRing.maximalIdeal v) := ⟨by
    ext a
    change a ∈ IsLocalRing.maximalIdeal v ↔ (algebraMap v RL a) ∈ p_w
    rw [hp_mem]
    change a ∈ IsLocalRing.maximalIdeal v ↔ w.valuation (algebraMap F L a.val) < 1
    rw [v.valuation_lt_one_iff a]
    refine Iff.symm ⟨?_, ?_⟩
    · intro hlt
      by_contra hge; push Not at hge
      have hpos : 0 < v.valuation a.val := by
        by_contra h0; push Not at h0
        have := le_antisymm h0 (zero_le (a := v.valuation a.val))
        exact not_le_of_gt zero_lt_one (this ▸ hge)
      have ha_ne : a.val ≠ 0 := (Valuation.ne_zero_iff v.valuation).mp hpos.ne'
      have hinv : a.val⁻¹ ∈ v := (v.valuation_le_one_iff a.val⁻¹).mp (by
        rw [map_inv₀]; exact (inv_le_one₀ hpos).mpr hge)
      have hinv_w : algebraMap F L a.val⁻¹ ∈ w := by
        change a.val⁻¹ ∈ w.comap (algebraMap F L); rw [hcomap]; exact hinv
      have hw_ge : 1 ≤ w.valuation (algebraMap F L a.val) := by
        have h1 := (w.valuation_le_one_iff (algebraMap F L a.val⁻¹)).mpr hinv_w
        rw [map_inv₀, map_inv₀] at h1
        exact (inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr
          ((map_ne_zero _).mpr ha_ne)))).mp h1
      exact hlt.not_ge hw_ge
    · intro hlt
      refine lt_of_le_of_ne ((w.valuation_le_one_iff (algebraMap F L a.val)).mpr (by
        change a.val ∈ w.comap (algebraMap F L); rw [hcomap]; exact a.property)) fun heq => ?_
      have hne : a.val ≠ 0 := fun h0 => by rw [h0, map_zero, map_zero] at heq; exact zero_ne_one heq
      have hinv_w : (algebraMap F L a.val)⁻¹ ∈ w :=
        (w.valuation_le_one_iff (algebraMap F L a.val)⁻¹).mp (by rw [map_inv₀, heq, inv_one])
      have hinv_v : a.val⁻¹ ∈ v := by
        have hm : a.val⁻¹ ∈ w.comap (algebraMap F L) := by
          change algebraMap F L a.val⁻¹ ∈ w; rwa [map_inv₀]
        exact hcomap ▸ hm
      have hge := (v.valuation_le_one_iff a.val⁻¹).mpr hinv_v
      rw [map_inv₀] at hge
      have hpos : 0 < v.valuation a.val := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hne)
      exact hlt.not_ge ((inv_le_one₀ hpos).mp hge)⟩
  have hp_ne_bot : p_w ≠ ⊥ := by
    obtain ⟨π, hπ_irr⟩ := IsDiscreteValuationRing.exists_irreducible v
    have hπ_max : π ∈ IsLocalRing.maximalIdeal v := hπ_irr.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π
    have hπ_p : algebraMap v RL π ∈ p_w := by
      have := hp_over.over; rw [this] at hπ_max; exact hπ_max
    intro hbot; rw [hbot, Ideal.mem_bot] at hπ_p
    have hπ0 : π = 0 := Subtype.ext (by
      have := congrArg Subtype.val hπ_p
      exact (map_eq_zero (algebraMap F L)).mp this)
    exact hπ_irr.ne_zero hπ0
  haveI : IsDiscreteValuationRing (Localization.AtPrime p_w) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain RL hp_ne_bot _
  -- Build ring isomorphism Localization.AtPrime p_w ≃+* w via IsLocalization.lift into L!
  let incRL : RL →+* w :=
    { toFun := fun x => ⟨x.val, hle x.property⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hunit_w : ∀ s : p_w.primeCompl, IsUnit (incRL s.val) := fun s =>
    IsLocalRing.notMem_maximalIdeal.mp s.property
  let φ : Localization.AtPrime p_w →+* w :=
    IsLocalization.lift (M := p_w.primeCompl) (g := incRL) hunit_w
  let ψ : Localization.AtPrime p_w →+* L := w.subtype.comp φ
  have hψ_alg : ∀ x : RL, ψ (algebraMap RL (Localization.AtPrime p_w) x) = x.val := fun x => by
    change (φ (algebraMap RL (Localization.AtPrime p_w) x)).val = x.val
    rw [IsLocalization.lift_eq]; rfl
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have hψ_eq : ψ a = ψ b := congrArg Subtype.val hab
    obtain ⟨x1, s1, rfl⟩ := IsLocalization.exists_mk'_eq p_w.primeCompl a
    obtain ⟨x2, s2, rfl⟩ := IsLocalization.exists_mk'_eq p_w.primeCompl b
    have hmul : ∀ (x : RL) (s : p_w.primeCompl), ψ (IsLocalization.mk' _ x s) * s.val.val = x.val :=
      fun x s => by
        rw [← hψ_alg s.val, ← map_mul, mul_comm, IsLocalization.mk'_spec', hψ_alg]
    have hprod : (x1 * s2.val).val = (x2 * s1.val).val := by
      calc x1.val * s2.val.val
          = ψ (IsLocalization.mk' _ x1 s1) * s1.val.val * s2.val.val := by rw [hmul]
        _ = ψ (IsLocalization.mk' _ x2 s2) * s2.val.val * s1.val.val := by rw [hψ_eq]; ring
        _ = x2.val * s1.val.val := by rw [hmul]
    have hRL : x1 * s2.val = x2 * s1.val := Subtype.ext hprod
    exact IsLocalization.mk'_eq_of_eq (by rw [mul_comm s1.val x2, mul_comm s2.val x1]; exact hRL.symm)
  have hφ_surj : Function.Surjective φ :=
    lift_loc_surjective v w hle p_w hp_ne_bot hp_mem incRL (fun _ => rfl) hunit_w
  let eqv : Localization.AtPrime p_w ≃+* w := RingEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  exact ⟨IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eqv, hp_prime, hp_ne_bot, hp_over, hp_mem⟩

/-- The canonical map `RL → w.residueField` is surjective when `w` lies over a DVR `v` of `F`. -/
lemma surjective_residue_of_comap {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (v : ValuationSubring F) [IsDiscreteValuationRing v]
    (w : ValuationSubring L) (hcomap : w.comap (algebraMap F L) = v) :
    let RL := integralClosure v L
    have hle : RL.toSubring ≤ w.toSubring := fun _ hx =>
      integral_mem_valuationSubring v w (fun c hc => by rw [← hcomap] at hc; exact hc) hx
    Function.Surjective ((IsLocalRing.residue w).comp (Subring.inclusion hle)) := by
  intro RL hle z
  obtain ⟨_, hp_prime, hp_ne_bot, _, hp_mem⟩ := dvr_and_prime_of_comap v w hcomap
  let p_w : Ideal RL := Ideal.comap (Subring.inclusion hle) (IsLocalRing.maximalIdeal w)
  haveI : p_w.IsPrime := hp_prime
  haveI : p_w.IsMaximal := hp_prime.isMaximal hp_ne_bot
  let Loc := Localization.AtPrime p_w
  let incRL : RL →+* w :=
    { toFun := fun x => ⟨x.val, hle x.property⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hunit_w : ∀ s : p_w.primeCompl, IsUnit (incRL s.val) := fun s =>
    IsLocalRing.notMem_maximalIdeal.mp s.property
  let φ : Loc →+* w :=
    IsLocalization.lift (M := p_w.primeCompl) (g := incRL) hunit_w
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨r, hr⟩ := lift_loc_surjective v w hle p_w hp_ne_bot hp_mem incRL (fun _ => rfl) hunit_w y
  obtain ⟨a, s, hrs⟩ := IsLocalization.exists_mk'_eq p_w.primeCompl r
  have hst : ∃ t : RL, s.val * t - 1 ∈ p_w := by
    obtain ⟨t, i, hi, hit⟩ := Ideal.IsMaximal.exists_inv ‹p_w.IsMaximal› s.property
    refine ⟨t, ?_⟩
    rw [show s.val * t - 1 = -i by
      exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, mul_comm s.val t, hit, sub_self])]
    exact p_w.neg_mem hi
  obtain ⟨t, ht⟩ := hst
  refine ⟨a * t, ?_⟩
  have hmul : y * incRL s.val = incRL a := by
    have h1 : φ (r * algebraMap RL Loc s.val) = φ (algebraMap RL Loc a) := by
      rw [← hrs, mul_comm, IsLocalization.mk'_spec']
    rw [map_mul, hr] at h1
    have hφa : ∀ x : RL, φ (algebraMap RL Loc x) = incRL x := fun x => IsLocalization.lift_eq _ x
    rw [hφa, hφa] at h1; exact h1
  have hsub : incRL (s.val * t - 1) ∈ IsLocalRing.maximalIdeal w := ht
  have hres_st : IsLocalRing.residue w (incRL s.val) *
      IsLocalRing.residue w (incRL t) = 1 := by
    have := Ideal.Quotient.eq_zero_iff_mem.mpr hsub
    change IsLocalRing.residue w (incRL (s.val * t - 1)) = 0 at this
    rw [map_sub, map_mul, map_one] at this
    exact sub_eq_zero.mp this
  change IsLocalRing.residue w (incRL (a * t)) = IsLocalRing.residue w y
  rw [map_mul, map_mul, ← hmul, map_mul, mul_assoc, hres_st, mul_one]

/-- Transport a valuation subring `w` along `g : L ≃ₐ[F] L`: `w.comap g.toRingHom` is a DVR
lying over `v` whenever `w` is. -/
lemma dvr_comap_algEquiv {F L : Type*} [Field F] [Field L] [Algebra F L]
    (v : ValuationSubring F) (w : ValuationSubring L) [IsDiscreteValuationRing w]
    (hcomap : w.comap (algebraMap F L) = v) (g : L ≃ₐ[F] L) :
    IsDiscreteValuationRing (w.comap g.toRingHom) ∧
    (w.comap g.toRingHom).comap (algebraMap F L) = v := by
  let e : w.comap g.toRingHom ≃+* w :=
    { toFun := fun x => ⟨g x.val, x.property⟩
      invFun := fun y => ⟨g.symm y.val, by
        change g (g.symm y.val) ∈ w; rw [g.apply_symm_apply]; exact y.property⟩
      left_inv := fun x => Subtype.ext (g.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (g.apply_symm_apply y.val)
      map_mul' := fun x y => Subtype.ext (map_mul g x.val y.val)
      map_add' := fun x y => Subtype.ext (map_add g x.val y.val) }
  refine ⟨IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm, ?_⟩
  ext c; change g (algebraMap F L c) ∈ w ↔ c ∈ v
  rw [g.commutes, ← hcomap]; rfl

/-- In a global function field `L` over `kL`, any unit `x : Lˣ` whose valuation is `1` at every
place of `L` lies in `kLˣ`. -/
lemma mem_const_of_divisor_zero {kL L : Type*} [Field kL] [Field L]
    [Algebra kL L] [Algebra (RatFunc kL) L]
    (hkL : IsGlobalFunctionField kL L) (x : Lˣ)
    (hdiv : divisor hkL (diagonalUnitsEmbedding hkL x) = 0) :
    ∃ c : kLˣ, algebraMap kL L c.val = x.val := by
  have halg : IsAlgebraic kL x.val := by
    by_contra htr
    have htr' : Transcendental kL x.val := htr
    have h1 := pole_lower_bound hkL x htr'
    rw [hdiv] at h1
    have hzero : Liuxiv.FunctionFieldIdeleDegree.weighted (-0 ⊔ 0 : GlobalFunctionFieldPlace kL L →₀ ℤ) = 0 := by simp
    rw [hzero] at h1
    have : FunctionField kL L := hkL.2.2.1
    have : IsScalarTower kL (RatFunc kL) L := hkL.2.1
    have := FunctionField.finiteDimensional_of_adjoin_transcendental htr'
    have hpos : (0 : ℤ) < Module.finrank kL⟮x.val⟯ L := by exact_mod_cast Module.finrank_pos
    omega
  obtain ⟨c, hc⟩ := hkL.2.2.2 x.val halg
  have hc0 : c ≠ 0 := fun h0 => x.ne_zero (by rw [← hc, h0, map_zero])
  exact ⟨Units.mk0 c hc0, hc⟩

end IntermediateFieldFF

end ICCDL
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from the verified Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.LocalIdeles2.
   The root and tangent-space arguments here use the common SatakeData interface. -/

noncomputable section
namespace ICCDL
open Liuxiv Liuxiv.FunctionFieldIdeleDivisor Liuxiv.FunctionFieldPrincipalDegree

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
    (π : Kˣ) (hπ : Liuxiv.DiscreteValuationOrder.ord w.valuation π = 1) :
    let hmem : π.val ∈ w := (w.valuation_le_one_iff _).mp
      ((Liuxiv.DiscreteValuationOrder.ord_pos_iff _ _).mp (by rw [hπ]; omega)).le
    Irreducible (⟨π.val, hmem⟩ : w) := by
  intro hmem
  have hmax : (⟨π.val, hmem⟩ : w) ∈ IsLocalRing.maximalIdeal w :=
    (w.valuation_lt_one_iff _).mpr ((Liuxiv.DiscreteValuationOrder.ord_pos_iff _ _).mp (by rw [hπ]; omega))
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible w
  have hϖ_ne : ϖ.val ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  have hϖ_ord : Liuxiv.DiscreteValuationOrder.ord w.valuation (Units.mk0 ϖ.val hϖ_ne) = 1 := by
    have hpos : 0 < Liuxiv.DiscreteValuationOrder.ord w.valuation (Units.mk0 ϖ.val hϖ_ne) :=
      (Liuxiv.DiscreteValuationOrder.ord_pos_iff _ _).mpr
        ((w.valuation_lt_one_iff ϖ).mp (hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ))
    have hle : Liuxiv.DiscreteValuationOrder.ord w.valuation (Units.mk0 ϖ.val hϖ_ne) ≤ 1 := by
      have hq : (⟨π.val, hmem⟩ : w) ∈ Ideal.span {ϖ} := hϖ.maximalIdeal_eq ▸ hmax
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hq
      have hv := congrArg (fun x : w => w.valuation x.val) hc
      rw [show (ϖ * c).val = ϖ.val * c.val from rfl, map_mul] at hv
      have h1 : w.valuation π.val ≤ w.valuation ϖ.val := by
        rw [hv]; simpa using mul_le_mul_right ((w.valuation_le_one_iff _).mpr c.property) (w.valuation ϖ.val)
      by_contra hgt; push Not at hgt
      exact h1.not_gt (by
        rw [← Liuxiv.DiscreteValuationOrder.pow_ord w.valuation π,
          show ϖ.val = (Units.mk0 ϖ.val hϖ_ne).val from rfl,
          ← Liuxiv.DiscreteValuationOrder.pow_ord w.valuation (Units.mk0 ϖ.val hϖ_ne), hπ]
        exact zpow_lt_zpow_right_of_lt_one₀ (Units.zero_lt _)
          (Valuation.IsRankOneDiscrete.generator_lt_one w.valuation) hgt)
    omega
  have hu_mem : π.val / ϖ.val ∈ w := (w.valuation_le_one_iff _).mp (by
    rw [map_div₀, ← Liuxiv.DiscreteValuationOrder.pow_ord w.valuation π,
      show ϖ.val = (Units.mk0 ϖ.val hϖ_ne).val from rfl,
      ← Liuxiv.DiscreteValuationOrder.pow_ord w.valuation (Units.mk0 ϖ.val hϖ_ne),
      hπ, hϖ_ord, zpow_one, div_self (Units.ne_zero _)])
  have hu_inv : ϖ.val / π.val ∈ w := (w.valuation_le_one_iff _).mp (by
    rw [map_div₀, ← Liuxiv.DiscreteValuationOrder.pow_ord w.valuation π,
      show ϖ.val = (Units.mk0 ϖ.val hϖ_ne).val from rfl,
      ← Liuxiv.DiscreteValuationOrder.pow_ord w.valuation (Units.mk0 ϖ.val hϖ_ne),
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
      Liuxiv.DiscreteValuationOrder.ord w0.valuation (Units.map (algebraMap F L).toMonoidHom y) =
      (p0.ramificationIdx v : ℤ) * Liuxiv.DiscreteValuationOrder.ord v.valuation y := by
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
  obtain ⟨πF, hπF⟩ := Liuxiv.DiscreteValuationOrder.exists_order_one v.valuation
  obtain ⟨πL, hπL⟩ := Liuxiv.DiscreteValuationOrder.exists_order_one w0.valuation
  have hπF_mem : πF.val ∈ v := (v.valuation_le_one_iff _).mp
    ((Liuxiv.DiscreteValuationOrder.ord_pos_iff _ _).mp (by rw [hπF]; omega)).le
  have hπF_max : (⟨πF.val, hπF_mem⟩ : v) ∈ mv :=
    (v.valuation_lt_one_iff _).mpr ((Liuxiv.DiscreteValuationOrder.ord_pos_iff _ _).mp (by rw [hπF]; omega))
  have hπF_irr : Irreducible (⟨πF.val, hπF_mem⟩ : v) := irreducible_of_ord_one v πF hπF
  have hπL_mem : πL.val ∈ w0 := (w0.valuation_le_one_iff _).mp
    ((Liuxiv.DiscreteValuationOrder.ord_pos_iff _ _).mp (by rw [hπL]; omega)).le
  have hπL_irr : Irreducible (⟨πL.val, hπL_mem⟩ : w0) := irreducible_of_ord_one w0 πL hπL
  have hmv_eq : mv = Ideal.span {⟨πF.val, hπF_mem⟩} := hπF_irr.maximalIdeal_eq
  have hmw0_eq : IsLocalRing.maximalIdeal w0 = Ideal.span {⟨πL.val, hπL_mem⟩} := hπL_irr.maximalIdeal_eq
  have hπF_ord : Liuxiv.DiscreteValuationOrder.ord w0.valuation
      (Units.map (algebraMap F L).toMonoidHom πF) = (p0.ramificationIdx v : ℤ) := by
    let k0 : ℕ := (Liuxiv.DiscreteValuationOrder.ord w0.valuation (Units.map (algebraMap F L).toMonoidHom πF)).toNat
    have hk0_nonneg : 0 ≤ Liuxiv.DiscreteValuationOrder.ord w0.valuation (Units.map (algebraMap F L).toMonoidHom πF) := by
      have hmem_p : algebraMap v RL ⟨πF.val, hπF_mem⟩ ∈ p0 :=
        (SetLike.ext_iff.mp hp0_over.over ⟨πF.val, hπF_mem⟩).mp hπF_max
      have hw_lt : w0.valuation (algebraMap F L πF.val) < 1 :=
        (hp0_mem (algebraMap v RL ⟨πF.val, hπF_mem⟩)).mp hmem_p
      exact ((Liuxiv.DiscreteValuationOrder.ord_pos_iff _ _).mpr hw_lt).le
    have hval_div : w0.valuation (algebraMap F L πF.val / πL.val ^ k0) = 1 := by
      have hk0_z : (k0 : ℤ) = Liuxiv.DiscreteValuationOrder.ord w0.valuation
          (Units.map (algebraMap F L).toMonoidHom πF) := Int.toNat_of_nonneg hk0_nonneg
      rw [map_div₀, map_pow,
        show w0.valuation (algebraMap F L πF.val) =
          (Valuation.IsRankOneDiscrete.generator w0.valuation : _) ^ (k0 : ℤ) by
            rw [hk0_z]
            exact (Liuxiv.DiscreteValuationOrder.pow_ord w0.valuation
              (Units.map (algebraMap F L).toMonoidHom πF)).symm,
        show w0.valuation πL.val =
          (Valuation.IsRankOneDiscrete.generator w0.valuation : _) ^ (1 : ℤ) by
            rw [← hπL]; exact (Liuxiv.DiscreteValuationOrder.pow_ord w0.valuation πL).symm,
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
  let m : ℤ := Liuxiv.DiscreteValuationOrder.ord v.valuation y
  let u : Fˣ := y * πF⁻¹ ^ m
  have hu_ord : Liuxiv.DiscreteValuationOrder.ord v.valuation u = 0 := by
    rw [Liuxiv.DiscreteValuationOrder.ord_mul, Liuxiv.DiscreteValuationOrder.ord_zpow,
      Liuxiv.DiscreteValuationOrder.ord_inv, hπF]; omega
  have hu_w0 : Liuxiv.DiscreteValuationOrder.ord w0.valuation (Units.map (algebraMap F L).toMonoidHom u) = 0 := by
    have hle : w0.valuation (algebraMap F L u.val) ≤ 1 := (w0.valuation_le_one_iff _).mpr (by
      change u.val ∈ w0.comap (algebraMap F L); rw [hcomap0]
      exact (v.valuation_le_one_iff _).mp ((Liuxiv.DiscreteValuationOrder.ord_nonneg_iff _ _).mp (by omega)))
    have hge : w0.valuation (algebraMap F L u⁻¹.val) ≤ 1 := (w0.valuation_le_one_iff _).mpr (by
      change u⁻¹.val ∈ w0.comap (algebraMap F L); rw [hcomap0]
      exact (v.valuation_le_one_iff _).mp ((Liuxiv.DiscreteValuationOrder.ord_nonneg_iff _ _).mp (by
        rw [Liuxiv.DiscreteValuationOrder.ord_inv]; omega)))
    have h1 := (Liuxiv.DiscreteValuationOrder.ord_nonneg_iff w0.valuation (Units.map (algebraMap F L).toMonoidHom u)).mpr hle
    have h2 := (Liuxiv.DiscreteValuationOrder.ord_nonneg_iff w0.valuation (Units.map (algebraMap F L).toMonoidHom u)⁻¹).mpr (by
      simpa [map_inv] using hge)
    rw [Liuxiv.DiscreteValuationOrder.ord_inv] at h2; omega
  have hy_eq : y = u * πF ^ m := by dsimp [u]; group
  rw [hy_eq, map_mul, map_zpow, Liuxiv.DiscreteValuationOrder.ord_mul,
    Liuxiv.DiscreteValuationOrder.ord_zpow, hu_w0, hπF_ord, ← hy_eq]; ring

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
        Liuxiv.DiscreteValuationOrder.ord w0.valuation (Units.map (algebraMap F L).toMonoidHom y) =
        (e_v : ℤ) * Liuxiv.DiscreteValuationOrder.ord v.val.valuation y) ∧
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
      Liuxiv.DiscreteValuationOrder.ord w0.valuation (Units.map (algebraMap F L).toMonoidHom y) =
      (e_v : ℤ) * Liuxiv.DiscreteValuationOrder.ord v.val.valuation y :=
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
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from the verified Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.LocalIdeles3.
   The root and tangent-space arguments here use the common SatakeData interface. -/

noncomputable section
namespace ICCDL
open MvPolynomial Liuxiv Liuxiv.FunctionFieldIdeleDivisor Liuxiv.FunctionFieldPrincipalDegree
open scoped Matrix

section LocalCompactAndOrd

private lemma local_compact_and_ord_L_aux {p : ℕ} [Fact p.Prime]
    {F L : Type} [Field F] [Field L] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    (ιLB : L →ₐ[F] AlgebraicClosure F)
    (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
    [v.val.valuation.IsRankOneDiscrete]
    (V : ValuationSubring (AlgebraicClosure F))
    [(V.comap ιLB.toRingHom).valuation.IsRankOneDiscrete]
    (hcomapF : V.comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (e_v : ℕ) (γ_v : V.ValueGroup)
    (hval_F : let inc := fun x : AlgebraicClosure F =>
                (↑(WithVal.toVal V.valuation x) : V.valuation.Completion)
              ∀ y : Fˣ, haveI := v.property
              Valued.v (inc (algebraMap F (AlgebraicClosure F) y.val)) =
                γ_v ^ Liuxiv.DiscreteValuationOrder.ord v.val.valuation y)
    (hord_map : let w0 := V.comap ιLB.toRingHom
                haveI := v.property
                haveI := (dvr_and_prime_of_comap (F := F) (L := L) v.val w0 (by
                  ext c; have hc := SetLike.ext_iff.mp hcomapF c
                  change ιLB (algebraMap F L c) ∈ V ↔ c ∈ v.val
                  rwa [ιLB.commutes c])).1
                ∀ y : Fˣ,
                  Liuxiv.DiscreteValuationOrder.ord w0.valuation
                    (Units.map (algebraMap F L).toMonoidHom y) =
                  (e_v : ℤ) * Liuxiv.DiscreteValuationOrder.ord v.val.valuation y) :
    let E := V.valuation.Completion
    let O : Subring E := (Valued.v (R := E)).valuationSubring.toSubring
    let inc : AlgebraicClosure F →+* E :=
      UniformSpace.Completion.coeRingHom.comp (WithVal.equiv V.valuation).symm.toRingHom
    let w0 : ValuationSubring L := V.comap ιLB.toRingHom
    letI := v.property
    let hw0_dvr := (dvr_and_prime_of_comap (F := F) (L := L) v.val w0 (by
      ext c; have hc := SetLike.ext_iff.mp hcomapF c
      change ιLB (algebraMap F L c) ∈ V ↔ c ∈ v.val
      rwa [ιLB.commutes c])).1
    letI := hw0_dvr
    let C : Set E := (O : Set E) ∩ closure (inc '' Set.range ιLB)
    ∃ γL : V.ValueGroup,
      IsCompact C ∧ C ⊆ (O : Set E) ∧
      0 < γL ∧ γL < 1 ∧
      γL ^ (e_v : ℤ) = γ_v ∧
      (∀ x : Lˣ, Valued.v (inc (ιLB x.val)) = γL ^ Liuxiv.DiscreteValuationOrder.ord w0.valuation x) ∧
      (∀ x ∈ closure (inc '' Set.range ιLB), x ≠ 0 →
        ∃ m : ℤ, Valued.v x = γL ^ m) := by
  letI : Algebra (ZMod p) F :=
    ((algebraMap (RatFunc (ZMod p)) F).comp
      (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
  letI : IsScalarTower (ZMod p) (RatFunc (ZMod p)) F :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra (ZMod p) L :=
    ((algebraMap F L).comp (algebraMap (ZMod p) F)).toAlgebra
  letI : IsScalarTower (ZMod p) F L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra (RatFunc (ZMod p)) L :=
    ((algebraMap F L).comp (algebraMap (RatFunc (ZMod p)) F)).toAlgebra
  letI : IsScalarTower (RatFunc (ZMod p)) F L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower (ZMod p) (RatFunc (ZMod p)) L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : FunctionField (ZMod p) L := Module.Finite.trans F L
  let kL := constSubfield p L
  letI : Algebra (RatFunc kL) L := (constRatFuncHom p L).toAlgebra
  let hkL : IsGlobalFunctionField kL L := isGlobalFunctionField_constSubfield p L
  let B := AlgebraicClosure F
  let E := V.valuation.Completion
  let O : Subring E := (Valued.v (R := E)).valuationSubring.toSubring
  let inc : B →+* E :=
    UniformSpace.Completion.coeRingHom.comp (WithVal.equiv V.valuation).symm.toRingHom
  let w0 : ValuationSubring L := V.comap ιLB.toRingHom
  have hcomap_FL : w0.comap (algebraMap F L) = v.val := by
    ext c; have hc := SetLike.ext_iff.mp hcomapF c
    change ιLB (algebraMap F L c) ∈ V ↔ c ∈ v.val
    rwa [ιLB.commutes c]
  haveI : IsDiscreteValuationRing v.val := v.property
  haveI : IsDiscreteValuationRing w0 :=
    (dvr_and_prime_of_comap (F := F) (L := L) v.val w0 hcomap_FL).1
  let w0P : GlobalFunctionFieldPlace kL L := placeEquiv hkL ⟨w0, inferInstance⟩
  have hinc_v : ∀ b : B, Valued.v (inc b) = V.valuation b := fun b =>
    Valued.valuedCompletion_apply (WithVal.toVal V.valuation b)
  obtain ⟨πL, hπL⟩ := Liuxiv.DiscreteValuationOrder.exists_order_one w0.valuation
  let γL : V.ValueGroup := Valued.v (inc (ιLB πL.val))
  have hγL_bd : 0 < γL ∧ γL < 1 := by
    have hγ_eq : γL = V.valuation (ιLB πL.val) := hinc_v _
    refine ⟨by rw [hγ_eq, zero_lt_iff, ne_eq, Valuation.zero_iff]
               exact fun h0 => πL.ne_zero (ιLB.injective (by rwa [map_zero])), ?_⟩
    have hlt := (Liuxiv.DiscreteValuationOrder.ord_pos_iff w0.valuation πL).mp (by rw [hπL]; omega)
    rw [hγ_eq]
    have hle : V.valuation (ιLB πL.val) ≤ 1 := (V.valuation_le_one_iff _).mpr ((w0.valuation_le_one_iff _).mp hlt.le)
    refine lt_of_le_of_ne hle fun he => hlt.not_ge ?_
    have hinv : w0.valuation πL.val⁻¹ ≤ 1 := (w0.valuation_le_one_iff _).mpr (by
      change ιLB πL.val⁻¹ ∈ V; rw [map_inv₀, ← V.valuation_le_one_iff, map_inv₀, he, inv_one])
    rw [map_inv₀] at hinv
    exact (inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr πL.ne_zero))).mp hinv
  have hval_L : ∀ x : Lˣ, Valued.v (inc (ιLB x.val)) =
      γL ^ Liuxiv.DiscreteValuationOrder.ord w0.valuation x := fun x => by
    let m : ℤ := Liuxiv.DiscreteValuationOrder.ord w0.valuation x
    let u : Lˣ := x * πL⁻¹ ^ m
    have hu_ord : Liuxiv.DiscreteValuationOrder.ord w0.valuation u = 0 := by
      rw [Liuxiv.DiscreteValuationOrder.ord_mul, Liuxiv.DiscreteValuationOrder.ord_zpow,
        Liuxiv.DiscreteValuationOrder.ord_inv, hπL]; omega
    have hu_le : V.valuation (ιLB u.val) ≤ 1 := (V.valuation_le_one_iff (ιLB u.val)).mpr
      ((w0.valuation_le_one_iff u.val).mp ((Liuxiv.DiscreteValuationOrder.ord_nonneg_iff w0.valuation u).mp (by omega)))
    have hu_ge : V.valuation (ιLB u⁻¹.val) ≤ 1 := (V.valuation_le_one_iff (ιLB u⁻¹.val)).mpr
      ((w0.valuation_le_one_iff u⁻¹.val).mp ((Liuxiv.DiscreteValuationOrder.ord_nonneg_iff w0.valuation u⁻¹).mp (by
        rw [Liuxiv.DiscreteValuationOrder.ord_inv]; omega)))
    have hu_eq : V.valuation (ιLB u.val) = 1 := le_antisymm hu_le (by
      have hpos : 0 < V.valuation (ιLB u.val) :=
        zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr fun h0 => u.ne_zero (ιLB.injective (by rwa [map_zero])))
      have hinv : (V.valuation (ιLB u.val))⁻¹ ≤ 1 := by
        simpa [map_inv₀] using hu_ge
      exact (inv_le_one₀ hpos).mp hinv)
    have hfac : ιLB x.val = ιLB u.val * ιLB πL.val ^ m := by
      have hU : x = u * πL ^ m := by dsimp [u]; group
      have h1 := congrArg (fun z : Lˣ => ιLB z.val) hU
      rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀] at h1
      exact h1
    rw [hinc_v, hfac, map_mul, map_zpow₀, hu_eq, one_mul, show γL = V.valuation (ιLB πL.val) from hinc_v _]
  have hγ_pow : γL ^ (e_v : ℤ) = γ_v := by
    obtain ⟨πF, hπF⟩ := Liuxiv.DiscreteValuationOrder.exists_order_one v.val.valuation
    have h1 := hval_F πF
    rw [hπF, zpow_one] at h1
    rw [← h1]
    have h2 := hval_L (Units.map (algebraMap F L).toMonoidHom πF)
    rw [hord_map πF, hπF, mul_one] at h2
    rw [show ιLB ((Units.map (algebraMap F L).toMonoidHom πF).val) = algebraMap F B πF.val from
      ιLB.commutes πF.val] at h2
    exact h2.symm
  have hclosure_val : ∀ x ∈ closure (inc '' Set.range ιLB), x ≠ 0 →
      ∃ m : ℤ, Valued.v x = γL ^ m := fun x hx hx0 =>
    val_in_zpowers_of_mem_closure hγL_bd.1 (by
      rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      by_cases hy0 : y = 0
      · left; simp [hy0]
      · right; exact ⟨_, hval_L (Units.mk0 y hy0)⟩) hx hx0
  let vLv : Valuation w0P.localField w0.ValueGroup := Valued.v
  haveI : vLv.IsRankOneDiscrete := w0P.localValuation_discrete hkL
  let gLv : w0.ValueGroup := (Valuation.IsRankOneDiscrete.generator vLv : _)
  have hgL_pos : 0 < gLv := Units.zero_lt _
  have hgL_lt1 : gLv < 1 := Valuation.IsRankOneDiscrete.generator_lt_one vLv
  have hgen_eq : gLv = (Valuation.IsRankOneDiscrete.generator w0.valuation : _) := by
    let g2 : w0.ValueGroup := (Valuation.IsRankOneDiscrete.generator w0.valuation : _)
    obtain ⟨y2, hy2⟩ := w0.valuation_surjective gLv
    have hy2n : y2 ≠ 0 := fun h0 => by rw [h0, map_zero] at hy2; exact hgL_pos.ne' hy2.symm
    let k1 := Liuxiv.DiscreteValuationOrder.ord w0.valuation (Units.mk0 y2 hy2n)
    have hk1 : g2 ^ k1 = gLv := by rw [← hy2]; exact Liuxiv.DiscreteValuationOrder.pow_ord _ _
    obtain ⟨y1, hy1⟩ := w0P.localValuation_surjective g2
    have hy1n : y1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hy1; exact (Units.zero_lt _).ne' hy1.symm
    let k2 := Liuxiv.DiscreteValuationOrder.ord vLv (Units.mk0 y1 hy1n)
    have hk2 : gLv ^ k2 = g2 := by rw [← hy1]; exact Liuxiv.DiscreteValuationOrder.pow_ord _ _
    have hlk_eq : gLv ^ (k2 * k1) = gLv := by rw [zpow_mul, hk2, hk1]
    have hlk : k2 * k1 = 1 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with h | h
      · exact ne_of_lt (by calc gLv = gLv ^ (1 : ℤ) := (zpow_one gLv).symm
          _ < gLv ^ (k2 * k1) := zpow_lt_zpow_right_of_lt_one₀ hgL_pos hgL_lt1 h) hlk_eq.symm
      · exact ne_of_lt (by calc gLv ^ (k2 * k1) < gLv ^ (1 : ℤ) := zpow_lt_zpow_right_of_lt_one₀ hgL_pos hgL_lt1 h
          _ = gLv := zpow_one gLv) hlk_eq
    have hk1_pos : 0 < k1 := by
      by_contra hle; push Not at hle
      exact hgL_lt1.not_ge (hk1 ▸ (by
        calc (1 : w0.ValueGroup) = g2 ^ (0 : ℤ) := (zpow_zero g2).symm
          _ ≤ g2 ^ k1 := zpow_le_zpow_right_of_le_one₀ (Units.zero_lt _)
            (Valuation.IsRankOneDiscrete.generator_lt_one w0.valuation).le hle))
    have hk1_1 : k1 = 1 := by
      have := Int.le_of_dvd one_pos ⟨k2, by rw [mul_comm]; exact hlk.symm⟩; omega
    rw [hk1_1, zpow_one] at hk1; exact hk1.symm
  have hcomp_C : IsCompact ((O : Set E) ∩ closure (inc '' Set.range ιLB)) := by
    let incL : L →+* E := inc.comp ιLB.toRingHom
    have hbd_L : ∀ (x : L) (n : ℤ), vLv (w0P.toLocal x) ≤ gLv ^ (-n) → Valued.v (incL x) ≤ γL ^ (-n) :=
      fun x n hx => by
        by_cases hx0 : x = 0
        · simp [hx0]
        · let xU : Lˣ := Units.mk0 x hx0
          rw [show incL x = inc (ιLB xU.val) from rfl, hval_L xU]
          have h1 : w0.valuation x ≤ gLv ^ (-n) := by
            have := hx; rw [show vLv (w0P.toLocal x) = w0.valuation x from w0P.valuation_algebraMap x] at this
            exact this
          rw [show w0.valuation x = (Valuation.IsRankOneDiscrete.generator w0.valuation : _) ^
              Liuxiv.DiscreteValuationOrder.ord w0.valuation xU from
            (Liuxiv.DiscreteValuationOrder.pow_ord w0.valuation xU).symm, ← hgen_eq] at h1
          have hle_n : -n ≤ Liuxiv.DiscreteValuationOrder.ord w0.valuation xU := by
            by_contra hlt; push Not at hlt
            exact h1.not_gt (zpow_lt_zpow_right_of_lt_one₀ hgL_pos hgL_lt1 hlt)
          exact zpow_le_zpow_right_of_le_one₀ hγL_bd.1 hγL_bd.2.le hle_n
    let f_dense : Set.range w0P.toLocal → E := fun z => incL (Classical.choose z.property)
    have hf_eq : ∀ x : L, f_dense ⟨w0P.toLocal x, ⟨x, rfl⟩⟩ = incL x := fun x => by
      dsimp [f_dense]
      congr 1; exact w0P.algebraMap_injective (Classical.choose_spec (⟨x, rfl⟩ : ∃ y, w0P.toLocal y = w0P.toLocal x))
    have hπL_v : vLv (w0P.toLocal πL.val) = gLv := by
      rw [show vLv (w0P.toLocal πL.val) = w0.valuation πL.val from w0P.valuation_algebraMap πL.val,
        show w0.valuation πL.val = (Valuation.IsRankOneDiscrete.generator w0.valuation : _) ^ (1 : ℤ) by
          rw [← hπL]; exact (Liuxiv.DiscreteValuationOrder.pow_ord w0.valuation πL).symm,
        zpow_one, ← hgen_eq]
    have huc : UniformContinuous f_dense := by
      rw [uniformContinuous_iff_eventually]
      intro U hU
      obtain ⟨ε, _, hε⟩ := (Valued.hasBasis_uniformity E V.ValueGroup).mem_iff.mp hU
      have hε_pos : 0 < MonoidWithZeroHom.ValueGroup₀.embedding ε.val :=
        MonoidWithZeroHom.ValueGroup₀.embedding_unit_pos ε
      have harch : ∃ n : ℤ, γL ^ (-n) < MonoidWithZeroHom.ValueGroup₀.embedding ε.val := by
        obtain ⟨b, hb⟩ := ValuationSubring.valuation_surjective V (MonoidWithZeroHom.ValueGroup₀.embedding ε.val)
        have hpos_b : 0 < V.valuation b := by rwa [hb]
        obtain ⟨πF, hπF⟩ := Liuxiv.DiscreteValuationOrder.exists_order_one v.val.valuation
        have hincb_ne : inc b ≠ 0 := fun h0 => hpos_b.ne' (by rw [← hinc_v b, h0, map_zero])
        obtain ⟨k, hk⟩ := archimedean_completion_alg v.val V hcomapF πF hπF (inc b) hincb_ne
        have hγ_eq : Valued.v (inc (algebraMap F B πF.val)) = γ_v := by
          have := hval_F πF; rw [hπF, zpow_one] at this; exact this
        refine ⟨-((k : ℤ) * (e_v : ℤ)), ?_⟩
        rw [neg_neg, zpow_mul', hγ_pow, zpow_natCast, ← hγ_eq, ← hb, ← hinc_v b]; exact hk.1
      obtain ⟨n, hn⟩ := harch
      let δ : vLv.ValueGroup₀ˣ :=
        Units.mk0 (vLv.restrict (w0P.toLocal (πL.val ^ (-n))))
          (ne_of_gt ((vLv.restrict_pos_iff _).mpr (by
            rw [map_zpow₀ w0P.toLocal, map_zpow₀, hπL_v]; exact zpow_pos hgL_pos (-n))))
      refine Filter.mem_of_superset
        (Filter.mem_comap.mpr ⟨{q : w0P.localField × w0P.localField | vLv.restrict (q.2 - q.1) < δ.1},
          (Valued.hasBasis_uniformity w0P.localField w0.ValueGroup).mem_of_mem (i := δ) trivial,
          fun _ hq => hq⟩) ?_
      rintro ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩⟩ hp
      apply hε
      change Valued.v.restrict (f_dense ⟨w0P.toLocal b, ⟨b, rfl⟩⟩ - f_dense ⟨w0P.toLocal a, ⟨a, rfl⟩⟩) < ε.val
      rw [hf_eq b, hf_eq a, ← map_sub, show b - a = -(a - b) by ring, map_neg, Valuation.map_neg]
      have h1 : vLv (w0P.toLocal (a - b)) ≤ gLv ^ (-n) := by
        have h0 := (Valuation.restrict_lt_iff_lt_embedding _).mp hp
        change vLv (w0P.toLocal b - w0P.toLocal a) <
          MonoidWithZeroHom.ValueGroup₀.embedding (vLv.restrict (w0P.toLocal (πL.val ^ (-n)))) at h0
        rw [Valuation.embedding_restrict, map_zpow₀ w0P.toLocal, map_zpow₀, hπL_v, ← map_sub,
          show b - a = -(a - b) by ring, map_neg, Valuation.map_neg] at h0
        exact h0.le
      rw [Valuation.restrict_lt_iff_lt_embedding]
      exact (hbd_L (a - b) n h1).trans_lt hn
    have hdense_rng : DenseRange (Subtype.val : Set.range w0P.toLocal → w0P.localField) := by
      rw [DenseRange, Subtype.range_coe]; exact w0P.algebraMap_denseRange
    have hdi : IsDenseInducing (Subtype.val : Set.range w0P.toLocal → w0P.localField) :=
      IsDenseInducing.mk Topology.IsInducing.subtypeVal hdense_rng
    let ιL : w0P.localField → E := hdi.extend f_dense
    have hιL_cont : Continuous ιL :=
      (Dense.uniformContinuous_extend w0P.algebraMap_denseRange huc).continuous
    have hιL_eq : ∀ x : L, ιL (w0P.toLocal x) = incL x := fun x =>
      (hdi.extend_eq huc.continuous ⟨w0P.toLocal x, ⟨x, rfl⟩⟩).trans (hf_eq x)
    have hcomp_img : IsCompact (ιL '' (w0P.localIntegers : Set w0P.localField)) :=
      (w0P.localIntegers_compact hkL).image hιL_cont
    have hC_closed : IsClosed ((O : Set E) ∩ closure (inc '' Set.range ιLB)) :=
      (Valued.isClosed_integer E).inter isClosed_closure
    have hC_sub : (O : Set E) ∩ closure (inc '' Set.range ιLB) ⊆
        ιL '' (w0P.localIntegers : Set w0P.localField) := fun y ⟨hyO, hycl⟩ => by
      rw [← hcomp_img.isClosed.closure_eq, mem_closure_iff]
      intro U hU hyU
      have hU' := hU.inter (Valued.isOpen_integer E)
      obtain ⟨_, ⟨hU1, hO1⟩, _, ⟨z, rfl⟩, rfl⟩ := mem_closure_iff.mp hycl _ hU' ⟨hyU, hyO⟩
      have hz_w0 : z ∈ w0 := by
        change ιLB z ∈ V; rw [← V.valuation_le_one_iff, ← hinc_v (ιLB z)]; exact hO1
      have hz_int : w0P.toLocal z ∈ w0P.localIntegers :=
        (w0P.mem_localIntegers_iff z).mpr hz_w0
      exact ⟨inc (ιLB z), hU1, ⟨w0P.toLocal z, hz_int, hιL_eq z⟩⟩
    exact hcomp_img.of_isClosed_subset hC_closed hC_sub
  exact ⟨γL, hcomp_C, Set.inter_subset_left, hγL_bd.1, hγL_bd.2, hγ_pow, hval_L, hclosure_val⟩

/-- For each place `v` of `F` and `V` extending `v` to `B = AlgebraicClosure F`, the set
`C := O_E ∩ closure (inc '' L)` is compact, and `Valued.v` on `closure (inc '' L) \ {0}` takes
values in `γL ^ ℤ` where `γL = Valued.v (inc πL)` satisfies `γL ^ e_v = γ_v`. -/
lemma local_compact_and_ord_L {p : ℕ} [Fact p.Prime]
    {F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
    [v.val.valuation.IsRankOneDiscrete]
    (V : ValuationSubring (AlgebraicClosure F))
    [(V.comap (algebraMap L (AlgebraicClosure F))).valuation.IsRankOneDiscrete]
    (hcomapF : V.comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (e_v : ℕ) (γ_v : V.ValueGroup)
    (hval_F : let inc := fun x : AlgebraicClosure F =>
                (↑(WithVal.toVal V.valuation x) : V.valuation.Completion)
              ∀ y : Fˣ, haveI := v.property
              Valued.v (inc (algebraMap F (AlgebraicClosure F) y.val)) =
                γ_v ^ Liuxiv.DiscreteValuationOrder.ord v.val.valuation y)
    (hord_map : let w0 := V.comap (algebraMap L (AlgebraicClosure F))
                haveI := v.property
                haveI := (dvr_and_prime_of_comap (F := F) (L := L) v.val w0 (by
                  ext c; exact (SetLike.ext_iff.mp hcomapF c))).1
                ∀ y : Fˣ,
                  Liuxiv.DiscreteValuationOrder.ord w0.valuation
                    (Units.map (algebraMap F L).toMonoidHom y) =
                  (e_v : ℤ) * Liuxiv.DiscreteValuationOrder.ord v.val.valuation y) :
    let E := V.valuation.Completion
    let O : Subring E := (Valued.v (R := E)).valuationSubring.toSubring
    let inc : AlgebraicClosure F →+* E :=
      UniformSpace.Completion.coeRingHom.comp (WithVal.equiv V.valuation).symm.toRingHom
    let w0 : ValuationSubring L := V.comap (algebraMap L (AlgebraicClosure F))
    letI := v.property
    let hw0_dvr := (dvr_and_prime_of_comap (F := F) (L := L) v.val w0 (by
      ext c; exact (SetLike.ext_iff.mp hcomapF c))).1
    letI := hw0_dvr
    let C : Set E := (O : Set E) ∩ closure (inc '' (L : Set (AlgebraicClosure F)))
    ∃ γL : V.ValueGroup,
      IsCompact C ∧ C ⊆ (O : Set E) ∧
      0 < γL ∧ γL < 1 ∧
      γL ^ (e_v : ℤ) = γ_v ∧
      (∀ x : Lˣ, Valued.v (inc x.val.val) = γL ^ Liuxiv.DiscreteValuationOrder.ord w0.valuation x) ∧
      (∀ x ∈ closure (inc '' (L : Set (AlgebraicClosure F))), x ≠ 0 →
        ∃ m : ℤ, Valued.v x = γL ^ m) := by
  have hrng : Set.range L.val = (L : Set (AlgebraicClosure F)) := by
    ext x; exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  haveI : (V.comap L.val.toRingHom).valuation.IsRankOneDiscrete :=
    inferInstanceAs ((V.comap (algebraMap L (AlgebraicClosure F))).valuation.IsRankOneDiscrete)
  obtain ⟨γL, h1, h2, h3, h4, h5, h6, h7⟩ :=
    local_compact_and_ord_L_aux (p := p) (F := F) (L := ↥L) L.val v V hcomapF e_v γ_v hval_F hord_map
  have hLval : L.val.toRingHom = algebraMap (↥L) (AlgebraicClosure F) := rfl
  refine ⟨γL, ?_, ?_, h3, h4, h5, fun x => ?_, ?_⟩
  · simpa only [hrng] using h1
  · simpa only [hrng] using h2
  · have hw : V.comap L.val.toRingHom = V.comap (algebraMap (↥L) (AlgebraicClosure F)) := by ext y; rfl
    have hord_eq : ∀ (w1 w2 : ValuationSubring ↥L) [w1.valuation.IsRankOneDiscrete] [w2.valuation.IsRankOneDiscrete],
        w1 = w2 → Liuxiv.DiscreteValuationOrder.ord w1.valuation x = Liuxiv.DiscreteValuationOrder.ord w2.valuation x := by
      intro w1 w2 i1 i2 he; subst he; cases Subsingleton.elim i1 i2; rfl
    exact (h6 x).trans (congrArg (γL ^ ·) (hord_eq _ _ hw))
  · simpa only [hrng] using h7

end LocalCompactAndOrd

section FiniteCosets

/-- Given a free abelian relation lattice `Λ_Q = {e : Fin n → ℤ | ∑ i, e i • w i ∈ Q}` and a
tuple `u : Fin n → Lˣ` satisfying `∏ i, u i ^ e i = 1` for all `e ∈ Λ_Q`, plus `hmd.2.2.2.1`
(`X` is spanned by `w` over `ℤ`), there exists `t : Fin r → Lˣ` with `TcV.ev t (w i) = u i` for
all `i` and `TcV.ev t d.1 = 1` for all `d ∈ D`. -/
lemma exists_torus_of_relations {n r : ℕ} {L : Type} [Field L]
    (w : Fin n → TcV.X r) (D : Finset (TcV.X r × TcV.X r))
    (hspan : ∀ a : TcV.X r, ∃ e : Fin n → ℤ, ∀ j, a j = ∑ i, e i * w i j)
    (u : Fin n → Lˣ)
    (hrel : ∀ e : Fin n → ℤ,
      (∑ i : Fin n, e i • w i) ∈ AddSubgroup.closure ((fun d => d.1) '' (D : Set (TcV.X r × TcV.X r))) →
      ∏ i : Fin n, u i ^ e i = 1) :
    ∃ t : Fin r → Lˣ, (∀ i : Fin n, TcV.ev t (w i) = u i) ∧ (∀ d ∈ D, TcV.ev t d.1 = 1) := by
  classical
  let Q : AddSubgroup (TcV.X r) :=
    AddSubgroup.closure ((fun d => d.1) '' (D : Set (TcV.X r × TcV.X r)))
  choose c_w hc_w using fun k : Fin r => hspan (Pi.single k 1)
  let t : Fin r → Lˣ := fun k => ∏ i : Fin n, u i ^ c_w k i
  have hpz : ∀ {α : Type} (s : Finset α) (f : α → Lˣ) (m : ℤ),
      (∏ a ∈ s, f a) ^ m = ∏ a ∈ s, f a ^ m := fun s f m => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_zpow, ih]
  have hps : ∀ {α : Type} (s : Finset α) (x : Lˣ) (f : α → ℤ),
      ∏ a ∈ s, x ^ f a = x ^ ∑ a ∈ s, f a := fun s x f => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]
  have hev_t : ∀ a : TcV.X r, TcV.ev t a = ∏ i : Fin n, u i ^ (∑ k : Fin r, c_w k i * a k) := fun a => by
    unfold TcV.ev
    simp_rw [t, hpz, ← zpow_mul]
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun i _ => hps _ _ _
  have hsum_eq : ∀ a : TcV.X r, ∑ i : Fin n, (∑ k : Fin r, c_w k i * a k) • w i = a := fun a => by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ k : Fin r, ∑ i : Fin n, c_w k i * a k * w i j
        = ∑ k : Fin r, (∑ i : Fin n, c_w k i * w i j) * a k :=
          Finset.sum_congr rfl fun k _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ k : Fin r, (Pi.single k (1 : ℤ) : Fin r → ℤ) j * a k :=
          Finset.sum_congr rfl fun k _ => by rw [← hc_w k j]
      _ = a j := by
          rw [Finset.sum_eq_single j (fun k _ hkj => by simp [Pi.single_eq_of_ne hkj.symm]) (by simp)]
          simp
  refine ⟨t, fun i0 => ?_, fun d hd => ?_⟩
  · rw [hev_t]
    let e : Fin n → ℤ := fun i => (∑ k : Fin r, c_w k i * w i0 k) - if i = i0 then 1 else 0
    have he_mem : ∑ i : Fin n, e i • w i ∈ Q := by
      have h0 : ∑ i : Fin n, e i • w i = 0 := by
        simp_rw [e, sub_smul, Finset.sum_sub_distrib, hsum_eq (w i0)]
        have : ∑ i : Fin n, (if i = i0 then (1 : ℤ) else 0) • w i = w i0 := by
          rw [Finset.sum_eq_single i0 (fun i _ hi => by simp [hi]) (by simp)]; simp
        rw [this, sub_self]
      rw [h0]; exact Q.zero_mem
    have h1 := hrel e he_mem
    have hsp : ∏ i : Fin n, u i ^ e i =
        (∏ i : Fin n, u i ^ (∑ k : Fin r, c_w k i * w i0 k)) * (u i0)⁻¹ := by
      have hterm : ∀ i : Fin n, u i ^ e i =
          u i ^ (∑ k : Fin r, c_w k i * w i0 k) * (u i ^ (if i = i0 then (1 : ℤ) else 0))⁻¹ := fun i => by
        dsimp [e]; rw [zpow_sub]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      congr 1; congr 1
      rw [Finset.prod_eq_single i0 (fun i _ hi => by simp [hi]) (by simp)]; simp
    exact mul_inv_eq_one.mp (hsp.symm.trans h1)
  · rw [hev_t]
    exact hrel (fun i => ∑ k : Fin r, c_w k i * d.1 k) (by
      rw [hsum_eq d.1]; exact AddSubgroup.subset_closure ⟨d, hd, rfl⟩)

/-- Abstract `(r, c, z)` pigeonhole lemma on a subgroup `kerDeg` of `Z(A)` equipped with
Galois-equivariant divisors `D_i(a) : Place(L) →₀ ℤ` of weighted degree `0` satisfying all
`Λ_Q`-relations: yields finitely many coset representatives `S_rep ⊆ kerDeg` such that every
`a ∈ kerDeg` decomposes as `b * k * r` with `r ∈ S_rep`, `b` arising from a `Gal(L/F)`-equivariant
tuple `u_i = ev t (w i)` (`t : Fin r → Lˣ`, `ev t d.1 = 1`), and `D_i(k) = 0` for all `i`. -/
lemma finite_cosets_from_divisors {n r : ℕ}
    {kL L : Type} [Field kL] [Field L] [Algebra kL L] [Algebra (RatFunc kL) L]
    (hkL : IsGlobalFunctionField kL L)
    {F : Type*} [Field F] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    (σL : (L ≃ₐ[F] L) →* Equiv.Perm (Fin n))
    (w : Fin n → TcV.X r) (D : Finset (TcV.X r × TcV.X r))
    (hspan : ∀ a : TcV.X r, ∃ e : Fin n → ℤ, ∀ j, a j = ∑ i, e i * w i j)
    {Hgrp : Type*} [CommGroup Hgrp]
    (divOf : Hgrp → Fin n → (GlobalFunctionFieldPlace kL L →₀ ℤ))
    (hdiv_one : ∀ i, divOf 1 i = 0)
    (hdiv_mul : ∀ a b i, divOf (a * b) i = divOf a i + divOf b i)
    (hdiv_inv : ∀ a i, divOf a⁻¹ i = -divOf a i)
    (hdiv_deg0 : ∀ a i, Liuxiv.FunctionFieldIdeleDegree.weighted (divOf a i) = 0)
    (hdiv_rel : ∀ (a : Hgrp) (e : Fin n → ℤ),
      (∑ i : Fin n, e i • w i) ∈ AddSubgroup.closure ((fun d => d.1) '' (D : Set (TcV.X r × TcV.X r))) →
      ∑ i : Fin n, e i • divOf a i = 0)
    (hdiv_gal : ∀ (a : Hgrp) (g : L ≃ₐ[F] L) (i : Fin n) (wP : GlobalFunctionFieldPlace kL L),
      letI : IsDiscreteValuationRing wP.valSubring := isDiscreteValuationRing wP hkL
      let wg := wP.valSubring.comap g.toRingHom
      letI : IsDiscreteValuationRing wg := by
        let e : wg ≃+* wP.valSubring :=
          { toFun := fun x => ⟨g x.val, x.property⟩
            invFun := fun y => ⟨g⁻¹ y.val, by change g (g.symm y.val) ∈ wP.valSubring; rw [g.apply_symm_apply]; exact y.property⟩
            left_inv := fun x => Subtype.ext (g.symm_apply_apply x.val)
            right_inv := fun y => Subtype.ext (g.apply_symm_apply y.val)
            map_mul' := fun x y => Subtype.ext (map_mul g x.val y.val)
            map_add' := fun x y => Subtype.ext (map_add g x.val y.val) }
        exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm
      divOf a (σL g i) wP = divOf a i (placeEquiv hkL ⟨wg, inferInstance⟩)) :
    ∃ S_rep : Finset Hgrp,
      ∀ a : Hgrp, ∃ r0 ∈ S_rep, ∃ t : Fin r → Lˣ,
        (∀ (g : L ≃ₐ[F] L) (i : Fin n), g (TcV.ev t (w i)).val = (TcV.ev t (w (σL g i))).val) ∧
        (∀ d ∈ D, TcV.ev t d.1 = 1) ∧
        (∀ i : Fin n, divOf (a * r0⁻¹) i = divisor hkL (diagonalUnitsEmbedding hkL (TcV.ev t (w i)))) := by
  classical
  haveI : Finite kL := hkL.1
  haveI : Finite (L ≃ₐ[F] L) := inferInstance
  let Q : AddSubgroup (TcV.X r) :=
    AddSubgroup.closure ((fun d => d.1) '' (D : Set (TcV.X r × TcV.X r)))
  let ΛQ : Submodule ℤ (Fin n → ℤ) :=
    { carrier := {e | ∑ i : Fin n, e i • w i ∈ Q}
      zero_mem' := by change ∑ i : Fin n, (0 : ℤ) • w i ∈ Q; simp [Q.zero_mem], add_mem' := fun {a b} ha hb => by
        change ∑ i : Fin n, (a i + b i) • w i ∈ Q
        simp_rw [add_smul, Finset.sum_add_distrib]; exact Q.add_mem ha hb
      smul_mem' := fun c e he => by
        change ∑ i : Fin n, (c * e i) • w i ∈ Q
        simp_rw [mul_smul, ← Finset.smul_sum]; exact Q.zsmul_mem he c }
  haveI : Module.Free ℤ ΛQ := inferInstance
  haveI : Module.Finite ℤ ΛQ := inferInstance
  let qQ : ℕ := Module.finrank ℤ ΛQ
  let bΛ : Module.Basis (Fin qQ) ℤ ΛQ := Module.finBasis ℤ ΛQ
  -- Finite Picard representatives R_L.
  obtain ⟨R_L, hRL_deg, hRL_rep⟩ := picZero_finite hkL
  -- Helper: divisor of g x at wP equals divisor of x at wP.comap g!
  have hdiv_gal_x : ∀ (g : L ≃ₐ[F] L) (x : Lˣ) (wP : GlobalFunctionFieldPlace kL L),
      letI : IsDiscreteValuationRing wP.valSubring := isDiscreteValuationRing wP hkL
      let wg := wP.valSubring.comap g.toRingHom
      letI : IsDiscreteValuationRing wg := by
        let e : wg ≃+* wP.valSubring :=
          { toFun := fun z => ⟨g z.val, z.property⟩
            invFun := fun y => ⟨g⁻¹ y.val, by change g (g.symm y.val) ∈ wP.valSubring; rw [g.apply_symm_apply]; exact y.property⟩
            left_inv := fun z => Subtype.ext (g.symm_apply_apply z.val)
            right_inv := fun y => Subtype.ext (g.apply_symm_apply y.val)
            map_mul' := fun a b => Subtype.ext (map_mul g a.val b.val)
            map_add' := fun a b => Subtype.ext (map_add g a.val b.val) }
        exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm
      divisor hkL (diagonalUnitsEmbedding hkL (Units.map g.toRingHom.toMonoidHom x)) wP =
      divisor hkL (diagonalUnitsEmbedding hkL x) (placeEquiv hkL ⟨wg, inferInstance⟩) := by
    intro g x wP
    haveI : IsDiscreteValuationRing wP.valSubring := isDiscreteValuationRing wP hkL
    let wg := wP.valSubring.comap g.toRingHom
    haveI : IsDiscreteValuationRing wg := by
      let e : wg ≃+* wP.valSubring :=
        { toFun := fun z => ⟨g z.val, z.property⟩
          invFun := fun y => ⟨g⁻¹ y.val, by change g (g.symm y.val) ∈ wP.valSubring; rw [g.apply_symm_apply]; exact y.property⟩
          left_inv := fun z => Subtype.ext (g.symm_apply_apply z.val)
          right_inv := fun y => Subtype.ext (g.apply_symm_apply y.val)
          map_mul' := fun a b => Subtype.ext (map_mul g a.val b.val)
          map_add' := fun a b => Subtype.ext (map_add g a.val b.val) }
      exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm
    let wgP := placeEquiv hkL ⟨wg, inferInstance⟩
    -- Compare via ord on wP.valSubring and wg: both are positive iff val < 1!
    have hiff : ∀ y : Lˣ,
        0 ≤ ordAt hkL wP (ideleGroupEquiv kL L (diagonalUnitsEmbedding hkL (Units.map g.toRingHom.toMonoidHom y)) wP) ↔
        0 ≤ ordAt hkL wgP (ideleGroupEquiv kL L (diagonalUnitsEmbedding hkL y) wgP) := fun y => by
      haveI : (valuationAt wP).IsRankOneDiscrete := wP.localValuation_discrete hkL
      haveI : (valuationAt wgP).IsRankOneDiscrete := wgP.localValuation_discrete hkL
      rw [show ordAt hkL wP _ = Liuxiv.DiscreteValuationOrder.ord (valuationAt wP) _ from rfl,
        show ordAt hkL wgP _ = Liuxiv.DiscreteValuationOrder.ord (valuationAt wgP) _ from rfl,
        Liuxiv.DiscreteValuationOrder.ord_nonneg_iff, Liuxiv.DiscreteValuationOrder.ord_nonneg_iff]
      change valuationAt wP _ ≤ 1 ↔ valuationAt wgP _ ≤ 1
      simp only [ideleGroupEquiv_apply, diagonalUnitsEmbedding_apply, valuationAt,
        wP.valuation_algebraMap, wgP.valuation_algebraMap,
        wP.valSubring.valuation_le_one_iff, wgP.valSubring.valuation_le_one_iff]
      rfl
    have hord_eq : ∀ (y : Lˣ),
        ordAt hkL wP (ideleGroupEquiv kL L (diagonalUnitsEmbedding hkL (Units.map g.toRingHom.toMonoidHom y)) wP) =
        ordAt hkL wgP (ideleGroupEquiv kL L (diagonalUnitsEmbedding hkL y) wgP) := fun y => by
      haveI : (valuationAt wP).IsRankOneDiscrete := wP.localValuation_discrete hkL
      haveI : (valuationAt wgP).IsRankOneDiscrete := wgP.localValuation_discrete hkL
      obtain ⟨π, hπ⟩ := Liuxiv.DiscreteValuationOrder.exists_order_one wg.valuation
      let gπ := Units.map g.toRingHom.toMonoidHom π
      have hord_any : ∀ (qP : GlobalFunctionFieldPlace kL L) (z : Lˣ),
          haveI : IsDiscreteValuationRing qP.valSubring := ((placeEquiv hkL).symm qP).property
          ordAt hkL qP (ideleGroupEquiv kL L (diagonalUnitsEmbedding hkL z) qP) =
          Liuxiv.DiscreteValuationOrder.ord qP.valSubring.valuation z := fun qP z => by
        haveI : IsDiscreteValuationRing qP.valSubring := ((placeEquiv hkL).symm qP).property
        haveI : (valuationAt qP).IsRankOneDiscrete := qP.localValuation_discrete hkL
        let g1 : qP.valSubring.ValueGroup := (Valuation.IsRankOneDiscrete.generator (valuationAt qP) : _)
        let g2 : qP.valSubring.ValueGroup := (Valuation.IsRankOneDiscrete.generator qP.valSubring.valuation : _)
        obtain ⟨y2, hy2⟩ := qP.valSubring.valuation_surjective g1
        have hy2n : y2 ≠ 0 := fun h0 => by rw [h0, map_zero] at hy2; exact (Units.zero_lt _).ne' hy2.symm
        let k1 := Liuxiv.DiscreteValuationOrder.ord qP.valSubring.valuation (Units.mk0 y2 hy2n)
        have hk1 : g2 ^ k1 = g1 := by rw [← hy2]; exact Liuxiv.DiscreteValuationOrder.pow_ord _ _
        obtain ⟨y1, hy1⟩ := qP.localValuation_surjective g2
        have hy1n : y1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hy1; exact (Units.zero_lt _).ne' hy1.symm
        let k2 := Liuxiv.DiscreteValuationOrder.ord (valuationAt qP) (Units.mk0 y1 hy1n)
        have hk2 : g1 ^ k2 = g2 := by rw [← hy1]; exact Liuxiv.DiscreteValuationOrder.pow_ord _ _
        have hlt_g1 : g1 < 1 := Valuation.IsRankOneDiscrete.generator_lt_one (valuationAt qP)
        have hlk : k2 * k1 = 1 := by
          have heq : g1 ^ (k2 * k1) = g1 := by rw [zpow_mul, hk2, hk1]
          by_contra hne; rcases lt_or_gt_of_ne hne with h | h
          · exact ne_of_lt (by calc g1 = g1 ^ (1 : ℤ) := (zpow_one g1).symm
              _ < g1 ^ (k2 * k1) := zpow_lt_zpow_right_of_lt_one₀ (Units.zero_lt _) hlt_g1 h) heq.symm
          · exact ne_of_lt (by calc g1 ^ (k2 * k1) < g1 ^ (1 : ℤ) := zpow_lt_zpow_right_of_lt_one₀ (Units.zero_lt _) hlt_g1 h
              _ = g1 := zpow_one g1) heq
        have hk1_pos : 0 < k1 := by
          by_contra hle; push Not at hle
          exact hlt_g1.not_ge (hk1 ▸ by
            calc (1 : qP.valSubring.ValueGroup) = g2 ^ (0 : ℤ) := (zpow_zero g2).symm
              _ ≤ g2 ^ k1 := zpow_le_zpow_right_of_le_one₀ (Units.zero_lt _)
                (Valuation.IsRankOneDiscrete.generator_lt_one qP.valSubring.valuation).le hle)
        have hk1_1 : k1 = 1 := by have := Int.le_of_dvd one_pos ⟨k2, by rw [mul_comm]; exact hlk.symm⟩; omega
        have hg_eq : g1 = g2 := by rw [hk1_1, zpow_one] at hk1; exact hk1.symm
        apply (Liuxiv.DiscreteValuationOrder.pow_strictAnti (valuationAt qP)).injective
        change g1 ^ Liuxiv.DiscreteValuationOrder.ord (valuationAt qP) _ =
          g1 ^ Liuxiv.DiscreteValuationOrder.ord qP.valSubring.valuation z
        rw [show g1 ^ Liuxiv.DiscreteValuationOrder.ord (valuationAt qP) _ = _ from
          Liuxiv.DiscreteValuationOrder.pow_ord (valuationAt qP) _,
          hg_eq, Liuxiv.DiscreteValuationOrder.pow_ord qP.valSubring.valuation z]
        simp only [ideleGroupEquiv_apply, diagonalUnitsEmbedding_apply, valuationAt]
        exact qP.valuation_algebraMap z.val
      have hord_wP_eq := hord_any wP
      have hord_wgP_eq : ∀ z : Lˣ,
          ordAt hkL wgP (ideleGroupEquiv kL L (diagonalUnitsEmbedding hkL z) wgP) =
          Liuxiv.DiscreteValuationOrder.ord wg.valuation z := fun z => hord_any wgP z
      rw [hord_wP_eq, hord_wgP_eq]
      -- Order-preserving equivalence of value groups ⇒ same ord!
      have hpos_iff : ∀ z : Lˣ,
          0 ≤ Liuxiv.DiscreteValuationOrder.ord wP.valSubring.valuation (Units.map g.toRingHom.toMonoidHom z) ↔
          0 ≤ Liuxiv.DiscreteValuationOrder.ord wg.valuation z := fun z => by
        rw [Liuxiv.DiscreteValuationOrder.ord_nonneg_iff, Liuxiv.DiscreteValuationOrder.ord_nonneg_iff,
          wP.valSubring.valuation_le_one_iff, wg.valuation_le_one_iff]; rfl
      have hlt_iff : ∀ z : Lˣ,
          0 < Liuxiv.DiscreteValuationOrder.ord wP.valSubring.valuation (Units.map g.toRingHom.toMonoidHom z) ↔
          0 < Liuxiv.DiscreteValuationOrder.ord wg.valuation z := fun z => by
        have h1 := hpos_iff z⁻¹; rw [map_inv, Liuxiv.DiscreteValuationOrder.ord_inv,
          Liuxiv.DiscreteValuationOrder.ord_inv] at h1
        have h2 := hpos_iff z; omega
      have hπ_wP : Liuxiv.DiscreteValuationOrder.ord wP.valSubring.valuation gπ = 1 := by
        have hpos : 0 < Liuxiv.DiscreteValuationOrder.ord wP.valSubring.valuation gπ :=
          (hlt_iff π).mpr (by rw [hπ]; omega)
        obtain ⟨ϖ, hϖ⟩ := Liuxiv.DiscreteValuationOrder.exists_order_one wP.valSubring.valuation
        let ginv_ϖ := Units.map g⁻¹.toRingHom.toMonoidHom ϖ
        have hϖ_pos : 0 < Liuxiv.DiscreteValuationOrder.ord wg.valuation ginv_ϖ :=
          (hlt_iff ginv_ϖ).mp (by
            have : Units.map g.toRingHom.toMonoidHom ginv_ϖ = ϖ := Units.ext (g.apply_symm_apply ϖ.val)
            rw [this, hϖ]; omega)
        have hdiv : 0 ≤ Liuxiv.DiscreteValuationOrder.ord wg.valuation (ginv_ϖ * π⁻¹) := by
          rw [Liuxiv.DiscreteValuationOrder.ord_mul, Liuxiv.DiscreteValuationOrder.ord_inv, hπ]; omega
        have hdiv' := (hpos_iff (ginv_ϖ * π⁻¹)).mpr hdiv
        have hgp_eq : Units.map g.toRingHom.toMonoidHom (ginv_ϖ * π⁻¹) = ϖ * gπ⁻¹ := by
          rw [map_mul, map_inv]; congr 1; exact Units.ext (g.apply_symm_apply ϖ.val)
        rw [hgp_eq, Liuxiv.DiscreteValuationOrder.ord_mul, Liuxiv.DiscreteValuationOrder.ord_inv, hϖ] at hdiv'
        omega
      let m := Liuxiv.DiscreteValuationOrder.ord wg.valuation y
      let u := y * π⁻¹ ^ m
      have hu0 : Liuxiv.DiscreteValuationOrder.ord wg.valuation u = 0 := by
        rw [Liuxiv.DiscreteValuationOrder.ord_mul, Liuxiv.DiscreteValuationOrder.ord_zpow,
          Liuxiv.DiscreteValuationOrder.ord_inv, hπ]; omega
      have hu0' : Liuxiv.DiscreteValuationOrder.ord wP.valSubring.valuation (Units.map g.toRingHom.toMonoidHom u) = 0 := by
        have h1 := (hpos_iff u).mpr (by omega)
        have h2 := (hpos_iff u⁻¹).mpr (by rw [Liuxiv.DiscreteValuationOrder.ord_inv]; omega)
        rw [map_inv, Liuxiv.DiscreteValuationOrder.ord_inv] at h2; omega
      have hy_eq : y = u * π ^ m := by dsimp [u]; group
      rw [hy_eq, map_mul, map_zpow, Liuxiv.DiscreteValuationOrder.ord_mul,
        Liuxiv.DiscreteValuationOrder.ord_zpow, hu0', hπ_wP, zero_add, mul_one]
      rw [Liuxiv.DiscreteValuationOrder.ord_mul, Liuxiv.DiscreteValuationOrder.ord_zpow, hu0, hπ, zero_add, mul_one]
    exact hord_eq x
  -- Step 1: For each a ∈ Hgrp, choose r(a) : Fin n → R_L and x(a) : Fin n → Lˣ.
  have hrep : ∀ a : Hgrp, ∀ i : Fin n,
      ∃ r0 ∈ R_L, ∃ x : Lˣ, divOf a i - r0 = divisor hkL (diagonalUnitsEmbedding hkL x) :=
    fun a i => hRL_rep (divOf a i) (hdiv_deg0 a i)
  choose rOf hrOf_mem xOf hxOf using hrep
  -- Step 2: For each occurring tuple r ∈ range rOf, choose basepoint a_r.
  let aBase : (Fin n → R_L) → Hgrp := fun rT =>
    if h : ∃ a : Hgrp, (fun i => (⟨rOf a i, hrOf_mem a i⟩ : R_L)) = rT then h.choose else 1
  have haBase_spec : ∀ a : Hgrp,
      ∀ i : Fin n, rOf (aBase (fun j => ⟨rOf a j, hrOf_mem a j⟩)) i = rOf a i := fun a i => by
    have hex : ∃ b : Hgrp, (fun j => (⟨rOf b j, hrOf_mem b j⟩ : R_L)) = fun j => ⟨rOf a j, hrOf_mem a j⟩ := ⟨a, rfl⟩
    dsimp only [aBase]; rw [dif_pos hex]
    exact congrArg Subtype.val (congrFun hex.choose_spec i)
  let uOf : Hgrp → Fin n → Lˣ := fun a i => xOf a i * (xOf (aBase (fun j => ⟨rOf a j, hrOf_mem a j⟩)) i)⁻¹
  have huOf_div : ∀ a i,
      divisor hkL (diagonalUnitsEmbedding hkL (uOf a i)) =
      divOf (a * (aBase (fun j => ⟨rOf a j, hrOf_mem a j⟩))⁻¹) i := fun a i => by
    dsimp [uOf]
    rw [map_mul, map_inv, divisor_mul, divisor_inv, ← hxOf a i, ← hxOf _ i, haBase_spec a i,
      hdiv_mul, hdiv_inv]
    abel
  -- Step 3: Build the finite invariants (r(a), c(a), z(a))!
  have hc_ex : ∀ (a : Hgrp) (g : L ≃ₐ[F] L) (i : Fin n),
      ∃ c : kLˣ, algebraMap kL L c.val =
        (Units.map g.toRingHom.toMonoidHom (uOf a i) * (uOf a (σL g i))⁻¹).val := fun a g i => by
    apply mem_const_of_divisor_zero hkL
    ext wP
    rw [map_mul, map_inv, divisor_mul, divisor_inv]
    simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.zero_apply]
    rw [hdiv_gal_x g (uOf a i) wP, huOf_div a i, huOf_div a (σL g i), hdiv_gal _ g i wP]
    omega
  choose cOf hcOf using hc_ex
  have hz_ex : ∀ (a : Hgrp) (k : Fin qQ),
      ∃ c : kLˣ, algebraMap kL L c.val = (∏ i : Fin n, uOf a i ^ (bΛ k).val i).val := fun a k => by
    apply mem_const_of_divisor_zero hkL
    have hdp : ∀ (s : Finset (Fin n)) (fn : Fin n → Lˣ),
        divisor hkL (diagonalUnitsEmbedding hkL (∏ i ∈ s, fn i)) =
        ∑ i ∈ s, divisor hkL (diagonalUnitsEmbedding hkL (fn i)) := fun s fn => by
      induction s using Finset.induction_on with
      | empty => simp [divisor_one]
      | @insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.sum_insert hx, map_mul, divisor_mul, ih]
    rw [hdp]
    have hdzp : ∀ (z : Lˣ) (k : ℤ),
        divisor hkL (diagonalUnitsEmbedding hkL (z ^ k)) =
        k • divisor hkL (diagonalUnitsEmbedding hkL z) := fun z k => by
      change Multiplicative.toAdd (divisorHom hkL (diagonalUnitsEmbedding hkL (z ^ k))) = _
      rw [map_zpow, map_zpow]
      rfl
    simp_rw [hdzp, huOf_div a]
    exact hdiv_rel _ (bΛ k).val (bΛ k).property
  choose zOf hzOf using hz_ex
  let InvType := (Fin n → R_L) × ((L ≃ₐ[F] L) → Fin n → kLˣ) × (Fin qQ → kLˣ)
  haveI : Finite InvType := inferInstance
  let invOf : Hgrp → InvType := fun a =>
    (fun i => ⟨rOf a i, hrOf_mem a i⟩, cOf a, zOf a)
  -- Choose one representative per occurring invariant in InvType (finite!).
  let F_img : Set InvType := Set.range invOf
  have hF_fin : F_img.Finite := Set.toFinite F_img
  let repOf : F_img → Hgrp := fun t => Classical.choose t.property
  have hrep_inv : ∀ t : F_img, invOf (repOf t) = t.val := fun t => Classical.choose_spec t.property
  letI : Fintype F_img := hF_fin.fintype
  let S_rep : Finset Hgrp := Finset.univ.image repOf
  refine ⟨S_rep, fun a => ?_⟩
  let r0 : Hgrp := repOf ⟨invOf a, ⟨a, rfl⟩⟩
  have hr0_mem : r0 ∈ S_rep := Finset.mem_image.mpr ⟨⟨invOf a, ⟨a, rfl⟩⟩, Finset.mem_univ _, rfl⟩
  have hinv_eq : invOf r0 = invOf a := hrep_inv ⟨invOf a, ⟨a, rfl⟩⟩
  have hr_eq : (fun j => (⟨rOf r0 j, hrOf_mem r0 j⟩ : R_L)) = fun j => ⟨rOf a j, hrOf_mem a j⟩ :=
    congrArg Prod.fst hinv_eq
  have hc_eq : cOf r0 = cOf a := congrArg (fun x => x.2.1) hinv_eq
  have hz_eq : zOf r0 = zOf a := congrArg (fun x => x.2.2) hinv_eq
  let u : Fin n → Lˣ := fun i => uOf a i * (uOf r0 i)⁻¹
  have hu_gal : ∀ (g : L ≃ₐ[F] L) (i : Fin n), g (u i).val = (u (σL g i)).val := fun g i => by
    have h1 : Units.map g.toRingHom.toMonoidHom (uOf a i) * (uOf a (σL g i))⁻¹ =
        Units.map g.toRingHom.toMonoidHom (uOf r0 i) * (uOf r0 (σL g i))⁻¹ := Units.ext (by
      rw [← hcOf a g i, ← hcOf r0 g i, hc_eq])
    have h2 : Units.map g.toRingHom.toMonoidHom (u i) = u (σL g i) := by
      have hgen : ∀ (f : Lˣ →* Lˣ),
          f (uOf a i) * (uOf a (σL g i))⁻¹ = f (uOf r0 i) * (uOf r0 (σL g i))⁻¹ →
          f (uOf a i) * (f (uOf r0 i))⁻¹ = uOf a (σL g i) * (uOf r0 (σL g i))⁻¹ := by
        intro f hf
        have hs : f (uOf a i) = f (uOf r0 i) * (uOf r0 (σL g i))⁻¹ * uOf a (σL g i) := by
          simpa [mul_assoc] using congrArg (· * uOf a (σL g i)) hf
        rw [hs]
        calc f (uOf r0 i) * (uOf r0 (σL g i))⁻¹ * uOf a (σL g i) * (f (uOf r0 i))⁻¹
            = (f (uOf r0 i) * (f (uOf r0 i))⁻¹) * (uOf a (σL g i) * (uOf r0 (σL g i))⁻¹) := by
              rw [mul_assoc (f (uOf r0 i)), mul_assoc (f (uOf r0 i)),
                mul_comm ((uOf r0 (σL g i))⁻¹ * uOf a (σL g i)) _, ← mul_assoc]
              exact congrArg (f (uOf r0 i) * (f (uOf r0 i))⁻¹ * ·) (mul_comm _ _)
          _ = uOf a (σL g i) * (uOf r0 (σL g i))⁻¹ := by rw [mul_inv_cancel, one_mul]
      dsimp [u]; rw [map_mul, map_inv]
      exact hgen _ h1
    exact congrArg Units.val h2
  have hu_rel : ∀ e : Fin n → ℤ, ∑ i : Fin n, e i • w i ∈ Q → ∏ i : Fin n, u i ^ e i = 1 := fun e he => by
    have hbas : ∀ k : Fin qQ, ∏ i : Fin n, u i ^ (bΛ k).val i = 1 := fun k => by
      have h1 : ∏ i : Fin n, uOf a i ^ (bΛ k).val i = ∏ i : Fin n, uOf r0 i ^ (bΛ k).val i :=
        Units.ext (by rw [← hzOf a k, ← hzOf r0 k, hz_eq])
      simp_rw [u, mul_zpow, inv_zpow, Finset.prod_mul_distrib, Finset.prod_inv_distrib, h1, mul_inv_cancel]
    have he_rep : e = ∑ k : Fin qQ, bΛ.repr ⟨e, he⟩ k • (bΛ k).val := by
      have h := congrArg Subtype.val (bΛ.sum_repr ⟨e, he⟩)
      rw [Submodule.coe_sum] at h; exact h.symm
    have hprod_eq : ∀ (s : Finset (Fin qQ)),
        ∏ i : Fin n, u i ^ (∑ k ∈ s, bΛ.repr ⟨e, he⟩ k * (bΛ k).val i) = 1 := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih =>
        simp_rw [Finset.sum_insert hk, zpow_add, Finset.prod_mul_distrib, ih, mul_one]
        have hpz : ∏ i : Fin n, u i ^ (bΛ.repr ⟨e, he⟩ k * (bΛ k).val i) =
            (∏ i : Fin n, u i ^ (bΛ k).val i) ^ (bΛ.repr ⟨e, he⟩ k) := by
          have : ∀ (t : Finset (Fin n)) (f : Fin n → Lˣ) (m : ℤ),
              ∏ i ∈ t, f i ^ m = (∏ i ∈ t, f i) ^ m := fun t f m => by
            induction t using Finset.induction_on with
            | empty => simp
            | @insert x t hx iht => rw [Finset.prod_insert hx, Finset.prod_insert hx, mul_zpow, iht]
          rw [← this]; exact Finset.prod_congr rfl fun i _ => by rw [mul_comm, zpow_mul]
        rw [hpz, hbas k, one_zpow]
    have hfun : ∀ i : Fin n, e i = ∑ k : Fin qQ, bΛ.repr ⟨e, he⟩ k * (bΛ k).val i := fun i => by
      have := congrFun he_rep i; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    simpa [hfun] using hprod_eq Finset.univ
  obtain ⟨t, ht_w, ht_D⟩ := exists_torus_of_relations w D hspan u hu_rel
  refine ⟨r0, hr0_mem, t, fun g i => by rw [ht_w i, ht_w (σL g i)]; exact hu_gal g i, ht_D, fun i => ?_⟩
  rw [ht_w i]; dsimp [u]
  rw [map_mul, map_inv, divisor_mul, divisor_inv, huOf_div a i, huOf_div r0 i, hr_eq,
    hdiv_mul, hdiv_inv, hdiv_mul, hdiv_inv, hdiv_mul, hdiv_inv]
  abel

end FiniteCosets

end ICCDL
end
end
