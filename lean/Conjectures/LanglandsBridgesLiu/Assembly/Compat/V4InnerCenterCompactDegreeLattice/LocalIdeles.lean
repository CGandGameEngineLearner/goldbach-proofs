-- Adapted from community proof Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.LocalIdeles.
-- Source revision 53c4652e341906435b0aae45885bd5a229d2afa3, original SHA256 7af7f573972663871d85b79e3cac9a5535d25e2cd4482ad5ace48b32c2eecea1.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.Picard
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart4
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.EqsGroup
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.OrdComplete
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.GlobalDeg
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity.Degree

noncomputable section
namespace ICCDL
open scoped IntermediateField
open LB4Liuxiv LB4Liuxiv.FunctionFieldIdeleDivisor LB4Liuxiv.FunctionFieldPrincipalDegree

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
    have hzero : LB4Liuxiv.FunctionFieldIdeleDegree.weighted (-0 ⊔ 0 : GlobalFunctionFieldPlace kL L →₀ ℤ) = 0 := by simp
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
