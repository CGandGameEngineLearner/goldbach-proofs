import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.Divisors
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.FiniteFieldsCard
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage3.CuspsPoly

-- SPDX-License-Identifier: Apache-2.0

/-!
# Finite Field Jacobians (`Pic0 (ZMod 7)`, `Pic0 (ZMod 3)`) & Good-Prime Cusp Non-Vanishing

Combines:
1. Re-exported finite-field Jacobian bounds from `Stage2.FiniteFieldsCard`:
   - `pic0_ZMod7_card` (`|Pic0 (ZMod 7)| = 659`) and
     `pic0_ZMod7_659_smul : ∀ x : Pic0 (ZMod 7), (659 : ℤ) • x = 0`.
   - `pic0_ZMod3_card` (`|Pic0 (ZMod 3)| = 91`) and
     `pic0_ZMod3_91_smul : ∀ x : Pic0 (ZMod 3), (91 : ℤ) • x = 0`.
2. Concrete integral definition of the two conjugate cubic cusp divisors `C₁, C₂` over `OK13`,
   exact compatibility with `Stage3.CuspsPoly` (`f1Mon`, `XrPoly`, `YrPoly`, `ZrPoly`) via
   an explicit algebra isomorphism `k[Y]/(cuspPy) ≃ₐ[k] k[z]/(f1Mon)` for every field `k` with
   `(13 : k) ≠ 0`, exact compatibility with good-reduction specialization `redDiv_OK13` /
   `redPic0_OK13`, and the universal non-vanishing theorem **`cusp_diff_ne_zero_mod_good_prime`**:
   for EVERY nonzero prime `𝔮` of `OK13` not dividing `13` (including `(7)` over `F49` and
   every prime above `3`) and every field extension `L` of `OK13 ⧸ 𝔮`, the reduced cusp
   difference `[C₁ - C₂]` is **nonzero** in `Pic0 (OK13 ⧸ 𝔮)` and `Pic0 L`.
-/

namespace BdmtvSplitCartan13
namespace Stage2

open Polynomial

/-! ## Section 1: General Ideal-Divisor Degree & Vanishing Membership Lemmas -/

private lemma ideal_le_iff_multiplicity_le {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {I J : Ideal (QfAffRing F)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    J ≤ I ↔ ∀ w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F),
      multiplicity w.asIdeal I ≤ multiplicity w.asIdeal J := by
  rw [← Ideal.dvd_iff_le]
  constructor
  · rintro ⟨K, rfl⟩ w
    have hK : K ≠ ⊥ := fun h0 => hJ (by rw [h0, Ideal.mul_bot])
    have hfin : FiniteMultiplicity w.asIdeal (I * K) :=
      FiniteMultiplicity.of_prime_left w.prime (mul_ne_zero hI hK)
    rw [multiplicity_mul w.prime hfin]
    exact Nat.le_add_right _ _
  · intro hle
    classical
    let S : Finset (IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) :=
      (Ideal.finite_factors (by rwa [Ideal.zero_eq_bot])).toFinset
    let K : Ideal (QfAffRing F) :=
      ∏ w ∈ S, w.asIdeal ^ (multiplicity w.asIdeal J - multiplicity w.asIdeal I)
    refine ⟨K, ?_⟩
    have hK_ne : K ≠ ⊥ :=
      Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ w.ne_bot
    apply idealDiv_injective hJ (mul_ne_zero hI hK_ne)
    rw [idealDiv_mul hI hK_ne]
    ext v
    cases v with
    | inr p => simp [idealDiv_apply_inf]
    | inl u =>
      simp only [Finsupp.add_apply, idealDiv_apply_fin]
      have hK_mult : multiplicity u.asIdeal K =
          multiplicity u.asIdeal J - multiplicity u.asIdeal I := by
        have haux : ∀ (T : Finset (IsDedekindDomain.HeightOneSpectrum (QfAffRing F)))
            (e : IsDedekindDomain.HeightOneSpectrum (QfAffRing F) → ℕ),
            (hT : ∏ w ∈ T, w.asIdeal ^ e w ≠ ⊥) →
            idealDiv (∏ w ∈ T, w.asIdeal ^ e w) hT =
              ∑ w ∈ T, (e w : ℤ) • Finsupp.single (Place.fin w) 1 := by
          intro T e
          induction T using Finset.induction_on with
          | empty =>
            intro hT
            have h1 : (∏ w ∈ (∅ : Finset _), w.asIdeal ^ e w) = ⊤ := by
              rw [Finset.prod_empty, Ideal.one_eq_top]
            revert hT; rw [h1]; intro _
            simp only [Finset.sum_empty]
            exact idealDiv_top (F := F)
          | @insert a s ha ih =>
            intro hT
            have hpa : a.asIdeal ^ e a ≠ ⊥ := pow_ne_zero _ a.ne_bot
            have hps : ∏ w ∈ s, w.asIdeal ^ e w ≠ ⊥ :=
              Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ w.ne_bot
            have hmul : (∏ w ∈ insert a s, w.asIdeal ^ e w) =
                (a.asIdeal ^ e a) * (∏ w ∈ s, w.asIdeal ^ e w) :=
              Finset.prod_insert ha
            have hdiv_pow : ∀ n : ℕ, (hn : a.asIdeal ^ n ≠ ⊥) →
                idealDiv (a.asIdeal ^ n) hn = (n : ℤ) • Finsupp.single (Place.fin a) 1 := by
              intro n
              induction n with
              | zero =>
                intro hn
                have h1 : a.asIdeal ^ 0 = ⊤ := by rw [pow_zero, Ideal.one_eq_top]
                revert hn; rw [h1]; intro _
                simp only [Nat.cast_zero, zero_smul]
                exact idealDiv_top (F := F)
              | succ m ihm =>
                intro hn
                have hm : a.asIdeal ^ m ≠ ⊥ := pow_ne_zero _ a.ne_bot
                have hrew : a.asIdeal ^ (m + 1) = a.asIdeal ^ m * a.asIdeal := pow_succ _ _
                have heq : idealDiv (a.asIdeal ^ (m + 1)) hn =
                    idealDiv (a.asIdeal ^ m * a.asIdeal) (mul_ne_zero hm a.ne_bot) := by
                  congr 1
                rw [heq, idealDiv_mul hm a.ne_bot, ihm hm, idealDiv_prime a,
                  Nat.cast_add, Nat.cast_one, add_smul, one_smul]
            have heq2 : idealDiv (∏ w ∈ insert a s, w.asIdeal ^ e w) hT =
                idealDiv (a.asIdeal ^ e a * ∏ w ∈ s, w.asIdeal ^ e w) (mul_ne_zero hpa hps) := by
              congr 1
            rw [heq2, idealDiv_mul hpa hps, hdiv_pow (e a) hpa, ih hps, Finset.sum_insert ha]
        have hprod_div := haux S _ hK_ne
        have hsum_apply : ∀ (T : Finset (IsDedekindDomain.HeightOneSpectrum (QfAffRing F)))
            (g : IsDedekindDomain.HeightOneSpectrum (QfAffRing F) → Div F) (p : Place F),
            (∑ w ∈ T, g w) p = ∑ w ∈ T, g w p := fun T g p => by
          induction T using Finset.induction_on with
          | empty => simp
          | insert a s ha _ => simp [Finset.sum_insert ha]
        have hu := congrFun (congrArg DFunLike.coe hprod_div) (Place.fin u)
        rw [idealDiv_apply_fin, hsum_apply] at hu
        by_cases huS : u ∈ S
        · rw [Finset.sum_eq_single u] at hu
          · rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hu
            exact_mod_cast hu
          · intro w _ hwu
            rw [Finsupp.smul_apply,
              Finsupp.single_eq_of_ne (fun h => hwu (Sum.inl.inj h).symm), smul_zero]
          · intro hnot; exact absurd huS hnot
        · have huJ : multiplicity u.asIdeal J = 0 := by
            apply multiplicity_eq_zero_of_not_dvd
            intro hdvd
            apply huS
            rw [Set.Finite.mem_toFinset]
            exact hdvd
          have huI : multiplicity u.asIdeal I = 0 := by
            have := hle u; omega
          rw [Finset.sum_eq_zero] at hu
          · rw [huJ, huI, Nat.sub_zero]
            exact_mod_cast hu
          · intro w hw
            have hwu : w ≠ u := fun h => huS (h ▸ hw)
            rw [Finsupp.smul_apply,
              Finsupp.single_eq_of_ne (fun h => hwu (Sum.inl.inj h).symm), smul_zero]
      rw [hK_mult]
      have h1 := hle u
      omega

/-- Exact degree of `idealDiv I`: `degDiv (idealDiv I hI) = finrank F (QfAffRing F ⧸ I)`. -/
theorem degDiv_idealDiv_eq_finrank {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {I : Ideal (QfAffRing F)} (hI : I ≠ ⊥) :
    degDiv (idealDiv I hI) = (Module.finrank F (QfAffRing F ⧸ I) : ℤ) := by
  classical
  have hstep : ∀ (w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F))
      (J : Ideal (QfAffRing F)) (hJ : J ≠ ⊥) (_ : Module.Finite F (QfAffRing F ⧸ J)),
      Module.Finite F (QfAffRing F ⧸ (w.asIdeal * J)) ∧
      (Module.finrank F (QfAffRing F ⧸ (w.asIdeal * J)) : ℤ) =
        (placeDeg (Place.fin w) : ℤ) + (Module.finrank F (QfAffRing F ⧸ J) : ℤ) := by
    intro w J hJ hfd_J
    have hwJ_ne : w.asIdeal * J ≠ ⊥ := mul_ne_zero w.ne_bot hJ
    have hwJ_le : w.asIdeal * J ≤ J := by rw [mul_comm]; exact Ideal.mul_le_left
    have hwJ_lt : w.asIdeal * J < J := by
      apply lt_of_le_of_ne hwJ_le
      intro heq
      have hm := congrArg (fun K => multiplicity w.asIdeal K) heq
      have hfin : FiniteMultiplicity w.asIdeal (w.asIdeal * J) :=
        FiniteMultiplicity.of_prime_left w.prime hwJ_ne
      rw [multiplicity_mul w.prime hfin,
        multiplicity_self (FiniteMultiplicity.of_prime_left w.prime w.ne_bot)] at hm
      omega
    obtain ⟨a, haJ, ha_notMem⟩ := IsConcreteLE.exists_of_lt hwJ_lt
    have ha0 : a ≠ 0 := fun h0 => ha_notMem (by rw [h0]; exact Submodule.zero_mem _)
    have ha_span_ne : Ideal.span ({a} : Set (QfAffRing F)) ≠ ⊥ :=
      mt Ideal.span_singleton_eq_bot.mp ha0
    have ha_mult : multiplicity w.asIdeal (Ideal.span ({a} : Set (QfAffRing F))) =
        multiplicity w.asIdeal J := by
      have hge : multiplicity w.asIdeal J ≤
          multiplicity w.asIdeal (Ideal.span ({a} : Set (QfAffRing F))) :=
        (ideal_le_iff_multiplicity_le hJ ha_span_ne).mp
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haJ)) w
      by_contra hne
      have hgt : multiplicity w.asIdeal J + 1 ≤
          multiplicity w.asIdeal (Ideal.span ({a} : Set (QfAffRing F))) := by omega
      apply ha_notMem
      have hspan_le : Ideal.span ({a} : Set (QfAffRing F)) ≤ w.asIdeal * J := by
        apply (ideal_le_iff_multiplicity_le hwJ_ne ha_span_ne).mpr
        intro u
        rw [multiplicity_mul u.prime (FiniteMultiplicity.of_prime_left u.prime hwJ_ne)]
        by_cases huw : u = w
        · subst huw
          rw [multiplicity_self (FiniteMultiplicity.of_prime_left u.prime u.ne_bot)]
          omega
        · have hndvd : ¬ u.asIdeal ∣ w.asIdeal := by
            rw [Ideal.dvd_iff_le]; intro hle
            have hmax := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
            exact huw (IsDedekindDomain.HeightOneSpectrum.ext
              (hmax.eq_of_le u.isPrime.ne_top hle)).symm
          rw [multiplicity_eq_zero_of_not_dvd hndvd, zero_add]
          exact (ideal_le_iff_multiplicity_le hJ ha_span_ne).mp
            (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haJ)) u
      exact hspan_le (Ideal.subset_span rfl)
    let π : (QfAffRing F ⧸ (w.asIdeal * J)) →ₗ[F] (QfAffRing F ⧸ J) :=
      { toFun := Ideal.Quotient.factor hwJ_le
        map_add' := fun x y => map_add (Ideal.Quotient.factor hwJ_le) x y
        map_smul' := fun c x => by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
          simp only [RingHom.id_apply, Algebra.smul_def, map_mul]
          rfl }
    have hπ_surj : Function.Surjective π := Ideal.Quotient.factor_surjective hwJ_le
    let ψ : QfAffRing F →ₗ[F] LinearMap.ker π :=
      { toFun := fun r => ⟨Ideal.Quotient.mk (w.asIdeal * J) (r * a), by
          rw [LinearMap.mem_ker]
          change Ideal.Quotient.mk J (r * a) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact J.mul_mem_left r haJ⟩
        map_add' := fun r1 r2 => by
          ext; change Ideal.Quotient.mk _ ((r1 + r2) * a) =
            Ideal.Quotient.mk _ (r1 * a) + Ideal.Quotient.mk _ (r2 * a)
          rw [add_mul, map_add]
        map_smul' := fun c r => by
          ext
          simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Algebra.smul_def, map_mul,
            mul_assoc]
          rfl }
    have hψ_ker : LinearMap.ker ψ = w.asIdeal.restrictScalars F := by
      ext r
      rw [LinearMap.mem_ker, Subtype.ext_iff]
      change Ideal.Quotient.mk (w.asIdeal * J) (r * a) = 0 ↔ r ∈ w.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem]
      constructor
      · intro hra
        by_cases hr0 : r = 0
        · rw [hr0]; exact Submodule.zero_mem _
        · have hra_ne : Ideal.span ({r * a} : Set (QfAffRing F)) ≠ ⊥ :=
            mt Ideal.span_singleton_eq_bot.mp (mul_ne_zero hr0 ha0)
          have hspan : Ideal.span ({r * a} : Set (QfAffRing F)) ≤ w.asIdeal * J :=
            Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hra)
          have hle_w := (ideal_le_iff_multiplicity_le hwJ_ne hra_ne).mp hspan w
          rw [multiplicity_mul w.prime (FiniteMultiplicity.of_prime_left w.prime hwJ_ne),
            multiplicity_self (FiniteMultiplicity.of_prime_left w.prime w.ne_bot)] at hle_w
          have hmul_span : Ideal.span ({r * a} : Set (QfAffRing F)) =
              Ideal.span ({r} : Set (QfAffRing F)) * Ideal.span ({a} : Set (QfAffRing F)) :=
            (Ideal.span_singleton_mul_span_singleton r a).symm
          rw [hmul_span, multiplicity_mul w.prime (FiniteMultiplicity.of_prime_left w.prime
            (by rw [← hmul_span]; exact hra_ne)), ha_mult] at hle_w
          have hr_pos : 1 ≤ multiplicity w.asIdeal (Ideal.span ({r} : Set (QfAffRing F))) := by omega
          have hdvd_r : w.asIdeal ∣ Ideal.span ({r} : Set (QfAffRing F)) := by
            by_contra hndvd
            rw [multiplicity_eq_zero_of_not_dvd hndvd] at hr_pos; omega
          exact (Ideal.dvd_iff_le.mp hdvd_r) (Ideal.subset_span rfl)
      · intro hr
        exact Ideal.mul_mem_mul hr haJ
    have hψ_surj : Function.Surjective ψ := by
      have hsup : w.asIdeal * J ⊔ Ideal.span ({a} : Set (QfAffRing F)) = J := by
        have hle_sup : w.asIdeal * J ⊔ Ideal.span ({a} : Set (QfAffRing F)) ≤ J :=
          sup_le hwJ_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haJ))
        have hsup_ne : w.asIdeal * J ⊔ Ideal.span ({a} : Set (QfAffRing F)) ≠ ⊥ :=
          ne_bot_of_le_ne_bot hwJ_ne le_sup_left
        apply le_antisymm hle_sup
        apply (ideal_le_iff_multiplicity_le hsup_ne hJ).mpr
        intro u
        by_cases huw : u = w
        · subst huw
          have h1 : multiplicity u.asIdeal (u.asIdeal * J ⊔ Ideal.span ({a} : Set (QfAffRing F))) ≤
              multiplicity u.asIdeal (Ideal.span ({a} : Set (QfAffRing F))) :=
            (ideal_le_iff_multiplicity_le hsup_ne ha_span_ne).mp le_sup_right u
          omega
        · have h1 : multiplicity u.asIdeal (w.asIdeal * J ⊔ Ideal.span ({a} : Set (QfAffRing F))) ≤
              multiplicity u.asIdeal (w.asIdeal * J) :=
            (ideal_le_iff_multiplicity_le hsup_ne hwJ_ne).mp le_sup_left u
          rw [multiplicity_mul u.prime (FiniteMultiplicity.of_prime_left u.prime hwJ_ne)] at h1
          have hndvd : ¬ u.asIdeal ∣ w.asIdeal := by
            rw [Ideal.dvd_iff_le]; intro hle
            have hmax := Ring.DimensionLEOne.maximalOfPrime w.ne_bot w.isPrime
            exact huw (IsDedekindDomain.HeightOneSpectrum.ext
              (hmax.eq_of_le u.isPrime.ne_top hle)).symm
          rw [multiplicity_eq_zero_of_not_dvd hndvd, zero_add] at h1
          exact h1
      rintro ⟨q, hq⟩
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hxJ : x ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp hq)
      rw [← hsup, Submodule.mem_sup] at hxJ
      rcases hxJ with ⟨y, hy, z, hz, rfl⟩
      rw [Ideal.mem_span_singleton] at hz
      rcases hz with ⟨r, rfl⟩
      refine ⟨r, Subtype.ext ?_⟩
      change Ideal.Quotient.mk (w.asIdeal * J) (r * a) = Ideal.Quotient.mk (w.asIdeal * J) (y + a * r)
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hy, zero_add, mul_comm a r]
    let eker : (QfAffRing F ⧸ w.asIdeal) ≃ₗ[F] LinearMap.ker π :=
      (Submodule.quotEquivOfEq (w.asIdeal.restrictScalars F) (LinearMap.ker ψ) hψ_ker.symm).trans
        (ψ.quotKerEquivOfSurjective hψ_surj)
    have hfin_ker : Module.finrank F (LinearMap.ker π) = placeDeg (Place.fin w) := by
      rw [← eker.finrank_eq]; rfl
    have hfd_w : Module.Finite F (QfAffRing F ⧸ w.asIdeal) :=
      Module.finite_of_finrank_pos (placeDeg_pos (Place.fin w))
    have hfd_ker : Module.Finite F (LinearMap.ker π) := Module.Finite.equiv eker
    have hfd_wJ : Module.Finite F (QfAffRing F ⧸ (w.asIdeal * J)) :=
      Module.Finite.of_exact (LinearMap.exact_subtype_ker_map π) hπ_surj
    refine ⟨hfd_wJ, ?_⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, hfin_ker] at hrn
    omega
  let S : Finset (IsDedekindDomain.HeightOneSpectrum (QfAffRing F)) :=
    (Ideal.finite_factors (by rwa [Ideal.zero_eq_bot])).toFinset
  have hprod : ∏ w ∈ S, w.asIdeal ^ multiplicity w.asIdeal I = I := by
    conv_rhs => rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hI]
    exact (finprod_eq_prod_of_mulSupport_subset
      (f := fun w : IsDedekindDomain.HeightOneSpectrum (QfAffRing F) =>
        w.asIdeal ^ multiplicity w.asIdeal I)
      (fun w hw => by
        rw [Function.mem_mulSupport] at hw
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        by_contra hndvd
        apply hw
        rw [multiplicity_eq_zero_of_not_dvd hndvd, pow_zero])).symm
  have haux : ∀ (T : Finset (IsDedekindDomain.HeightOneSpectrum (QfAffRing F)))
      (e : IsDedekindDomain.HeightOneSpectrum (QfAffRing F) → ℕ),
      (hT : ∏ w ∈ T, w.asIdeal ^ e w ≠ ⊥) →
      Module.Finite F (QfAffRing F ⧸ (∏ w ∈ T, w.asIdeal ^ e w)) ∧
      degDiv (idealDiv (∏ w ∈ T, w.asIdeal ^ e w) hT) =
        (Module.finrank F (QfAffRing F ⧸ (∏ w ∈ T, w.asIdeal ^ e w)) : ℤ) := by
    intro T e
    induction T using Finset.induction_on with
    | empty =>
      intro hT
      have h1 : (∏ w ∈ (∅ : Finset _), w.asIdeal ^ e w) = ⊤ := by
        rw [Finset.prod_empty, Ideal.one_eq_top]
      revert hT; rw [h1]; intro hT
      have hsub : Subsingleton (QfAffRing F ⧸ (⊤ : Ideal (QfAffRing F))) :=
        Ideal.Quotient.subsingleton_iff.mpr rfl
      refine ⟨⟨⟨∅, by ext x; simp [Subsingleton.elim x 0]⟩⟩, ?_⟩
      rw [idealDiv_top, map_zero, Module.finrank_zero_of_subsingleton, Nat.cast_zero]
    | @insert a s ha ih =>
      intro hT
      have hps : ∏ w ∈ s, w.asIdeal ^ e w ≠ ⊥ :=
        Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ w.ne_bot
      have hih := ih hps
      have hpow : ∀ n : ℕ, ∀ (J : Ideal (QfAffRing F)) (hJ : J ≠ ⊥)
          (_ : Module.Finite F (QfAffRing F ⧸ J)) (hNJ : a.asIdeal ^ n * J ≠ ⊥),
          Module.Finite F (QfAffRing F ⧸ (a.asIdeal ^ n * J)) ∧
          degDiv (idealDiv (a.asIdeal ^ n * J) hNJ) =
            (n : ℤ) * (placeDeg (Place.fin a) : ℤ) + degDiv (idealDiv J hJ) ∧
          (Module.finrank F (QfAffRing F ⧸ (a.asIdeal ^ n * J)) : ℤ) =
            (n : ℤ) * (placeDeg (Place.fin a) : ℤ) + (Module.finrank F (QfAffRing F ⧸ J) : ℤ) := by
        intro n
        induction n with
        | zero =>
          intro J hJ hfdJ hNJ
          have h0 : a.asIdeal ^ 0 * J = J := by rw [pow_zero, one_mul]
          revert hNJ; rw [h0]; intro _
          exact ⟨hfdJ, by simp, by simp⟩
        | succ m ihm =>
          intro J hJ hfdJ hNJ
          have hmJ : a.asIdeal ^ m * J ≠ ⊥ := mul_ne_zero (pow_ne_zero _ a.ne_bot) hJ
          have hrew : a.asIdeal ^ (m + 1) * J = a.asIdeal * (a.asIdeal ^ m * J) := by
            rw [pow_succ', mul_assoc]
          have h1 := ihm J hJ hfdJ hmJ
          have h2 := hstep a (a.asIdeal ^ m * J) hmJ h1.1
          refine ⟨by rw [hrew]; exact h2.1, ?_, ?_⟩
          · have hdiv : idealDiv (a.asIdeal ^ (m + 1) * J) hNJ =
                idealDiv (a.asIdeal * (a.asIdeal ^ m * J)) (mul_ne_zero a.ne_bot hmJ) := by
              congr 1
            rw [hdiv, idealDiv_mul a.ne_bot hmJ, idealDiv_prime a, map_add, degDiv_single,
              mul_one, h1.2.1, Nat.cast_add, Nat.cast_one]
            ring
          · rw [hrew, h2.2, h1.2.2, Nat.cast_add, Nat.cast_one]
            ring
      have hrew : (∏ w ∈ insert a s, w.asIdeal ^ e w) =
          a.asIdeal ^ e a * (∏ w ∈ s, w.asIdeal ^ e w) := Finset.prod_insert ha
      have h1 := hpow (e a) (∏ w ∈ s, w.asIdeal ^ e w) hps hih.1 (by rw [← hrew]; exact hT)
      refine ⟨by rw [hrew]; exact h1.1, ?_⟩
      have hdiv_eq : idealDiv (∏ w ∈ insert a s, w.asIdeal ^ e w) hT =
          idealDiv (a.asIdeal ^ e a * ∏ w ∈ s, w.asIdeal ^ e w) (by rw [← hrew]; exact hT) := by
        congr 1
      rw [hdiv_eq, h1.2.1, hih.2, ← h1.2.2, ← hrew]
  have hT : ∏ w ∈ S, w.asIdeal ^ multiplicity w.asIdeal I ≠ ⊥ := by rwa [hprod]
  have hres := (haux S (fun w => multiplicity w.asIdeal I) hT).2
  revert hT hres
  rw [hprod]
  intro _ hres
  exact hres

/-- Vanishing on an affine ideal divisor `idealDiv I` is equivalent to `toAffFunc d v ∈ I`. -/
theorem mem_homSpace_idealDiv_iff {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {I : Ideal (QfAffRing F)} (hI : I ≠ ⊥) (d : ℕ) (v : V d F) :
    v ∈ homSpace d (idealDiv I hI) ↔ toAffFunc d v ∈ I := by
  by_cases hv : v = 0
  · subst hv; simp
  · rw [mem_homSpace_iff]
    have ha0 : toAffFunc d v ≠ 0 := fun h0 => hv (toAffFunc_injective d (by rwa [map_zero]))
    have hspan_ne : Ideal.span ({toAffFunc d v} : Set (QfAffRing F)) ≠ ⊥ :=
      mt Ideal.span_singleton_eq_bot.mp ha0
    constructor
    · intro hle
      have h1 := hle hv
      have hspan_le : Ideal.span ({toAffFunc d v} : Set (QfAffRing F)) ≤ I := by
        apply (ideal_le_iff_multiplicity_le hI hspan_ne).mpr
        intro w
        have hw := h1 (Place.fin w)
        rw [idealDiv_apply_fin] at hw
        have hdiv_w : divHom d v hv (Place.fin w) =
            (multiplicity w.asIdeal (Ideal.span ({toAffFunc d v} : Set (QfAffRing F))) : ℤ) := by
          change ordAt (Place.fin w) (toFuncFieldUnit d v hv) + (d : ℤ) * H_Z F (Place.fin w) = _
          rw [H_Z_apply_fin, mul_zero, add_zero]
          have hu : toFuncFieldUnit d v hv =
              Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc d v))
                (by intro h0; exact ha0 (affToFuncField_injective F (by rwa [map_zero]))) := by
            ext; rfl
          rw [hu, ordAt_fin_algebraMap w ha0]
        rw [hdiv_w] at hw
        exact_mod_cast hw
      exact hspan_le (Ideal.subset_span rfl)
    · intro hmem _
      have hspan : Ideal.span ({toAffFunc d v} : Set (QfAffRing F)) ≤ I :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
      have hmult := (ideal_le_iff_multiplicity_le hI hspan_ne).mp hspan
      intro u
      cases u with
      | inr p =>
        rw [idealDiv_apply_inf]
        exact divHom_nonneg d v hv (Place.inf p)
      | inl w =>
        rw [idealDiv_apply_fin]
        have hdiv_w : divHom d v hv (Place.fin w) =
            (multiplicity w.asIdeal (Ideal.span ({toAffFunc d v} : Set (QfAffRing F))) : ℤ) := by
          change ordAt (Place.fin w) (toFuncFieldUnit d v hv) + (d : ℤ) * H_Z F (Place.fin w) = _
          rw [H_Z_apply_fin, mul_zero, add_zero]
          have hu : toFuncFieldUnit d v hv =
              Units.mk0 (algebraMap (QfAffRing F) (QfFuncField F) (toAffFunc d v))
                (by intro h0; exact ha0 (affToFuncField_injective F (by rwa [map_zero]))) := by
            ext; rfl
          rw [hu, ordAt_fin_algebraMap w ha0]
        rw [hdiv_w]
        exact_mod_cast hmult w

private lemma eq_of_homSpace_six_le {F : Type*} [Field F] [Fact ((13 : F) ≠ 0)]
    {E1 E2 : Div F} (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2)
    (hdeg1 : degDiv E1 = 3) (hdeg2 : degDiv E2 = 3)
    (hle : homSpace 6 E1 ≤ homSpace 6 E2) : E1 = E2 := by
  have hfin1 : Module.finrank F (homSpace 6 E1) = 19 := by
    have h := finrank_homSpace_eq 6 hE1 (by omega)
    omega
  have hfin2 : Module.finrank F (homSpace 6 E2) = 19 := by
    have h := finrank_homSpace_eq 6 hE2 (by omega)
    omega
  have heq_hom : homSpace 6 E1 = homSpace 6 E2 :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  let M : Div F := E1 ⊔ E2
  have hM_nn : 0 ≤ M := le_trans hE1 le_sup_left
  have hM_le_add : M ≤ E1 + E2 := by
    intro v
    have h1 : 0 ≤ E1 v := hE1 v
    have h2 : 0 ≤ E2 v := hE2 v
    simp only [M, Finsupp.sup_apply, Finsupp.add_apply]
    omega
  have hdegM_nn : 0 ≤ degDiv M := degDiv_nonneg_of_nonneg hM_nn
  have hdegM_le : degDiv M ≤ 6 := by
    have hsub_nn : 0 ≤ (E1 + E2) - M := sub_nonneg.mpr hM_le_add
    have hsub_deg := degDiv_nonneg_of_nonneg hsub_nn
    rw [map_sub, map_add, hdeg1, hdeg2] at hsub_deg
    omega
  have hhom_M : homSpace 6 E1 ≤ homSpace 6 M := by
    intro g hg
    have hg2 : g ∈ homSpace 6 E2 := heq_hom ▸ hg
    rw [mem_homSpace_iff] at hg hg2 ⊢
    intro hg0
    exact sup_le (hg hg0) (hg2 hg0)
  have hfinM : (Module.finrank F (homSpace 6 M) : ℤ) = 22 - degDiv M := by
    have h := finrank_homSpace_eq 6 hM_nn (by omega)
    omega
  have hmono : Module.finrank F (homSpace 6 E1) ≤ Module.finrank F (homSpace 6 M) :=
    Submodule.finrank_mono hhom_M
  have hdegM_ge : 3 ≤ degDiv M := by
    have hsub_nn : 0 ≤ M - E1 := sub_nonneg.mpr le_sup_left
    have hsub_deg := degDiv_nonneg_of_nonneg hsub_nn
    rw [map_sub, hdeg1] at hsub_deg
    omega
  have hdegM_eq : degDiv M = 3 := by omega
  have hE1M : E1 = M := eq_of_le_of_degDiv_eq le_sup_left (by omega)
  have hE2E1 : E2 ≤ E1 := hE1M.symm ▸ le_sup_right
  exact (eq_of_le_of_degDiv_eq hE2E1 (by omega)).symm

/-! ## Section 2: Integral `OK13` Cusp Polynomials and Exact Ring Identities -/

/-- Monic cubic polynomial `Y³ - w Y² + (5w - 10) Y + (2 - w)` over `OK13` defining the
`Y/Z`-coordinates of the cusp divisor `C₁`. -/
noncomputable def cuspPy : Polynomial Stage3.OK13 :=
  X ^ 3 + C ⟨0, -1⟩ * X ^ 2 + C ⟨-10, 5⟩ * X + C ⟨2, -1⟩

/-- Quadratic polynomial `(-5 - 4w) Y² + (10 + 7w) Y + (-3 - 2w)` expressing `X/Z` in terms
of `Y/Z` along the cusp divisor `C₁`. -/
noncomputable def cuspXy : Polynomial Stage3.OK13 :=
  C ⟨-5, -4⟩ * X ^ 2 + C ⟨10, 7⟩ * X + C ⟨-3, -2⟩

/-- Explicit degree-3 cofactor showing `qfPoly(cuspXy, Y, 1) = cuspPy * cuspQfCofactor`. -/
noncomputable def cuspQfCofactor : Polynomial Stage3.OK13 :=
  C ⟨-1110, -852⟩ * X ^ 3 + C ⟨3425, 2629⟩ * X ^ 2 + C ⟨-3141, -2411⟩ * X + C ⟨740, 568⟩

/-- Integral quadratic polynomial `z = (-14 - 11w) Y² + (33 + 25w) Y + (-15 - 9w)` giving the
isomorphism `k[Y]/(cuspPy) ≃ₐ[k] k[z]/(f1Mon)` with `Stage3.CuspsPoly.f1Mon`. -/
noncomputable def cuspZOfY : Polynomial Stage3.OK13 :=
  C ⟨-14, -11⟩ * X ^ 2 + C ⟨33, 25⟩ * X + C ⟨-15, -9⟩

/-- Integral quadratic polynomial `13 Y = (-23 + 10w) z² + (-25 + 11w) z + (156 - 65w)` giving
the inverse map `k[z]/(f1Mon) → k[Y]/(cuspPy)` away from `13`. -/
noncomputable def cuspYNum : Polynomial Stage3.OK13 :=
  C ⟨-23, 10⟩ * X ^ 2 + C ⟨-25, 11⟩ * X + C ⟨156, -65⟩

/-- Explicit inverse of `Stage3.ZrPoly` modulo `Stage3.f1Mon` scaled by `13³ = 2197`. -/
noncomputable def cuspZrInvPoly : Polynomial Stage3.OK13 :=
  C ⟨-1300, 533⟩ * X ^ 2 + C ⟨-91, 351⟩ * X + C ⟨13689, -3549⟩

private lemma ok13_C_mk_eq (a b : ℤ) :
    (C (⟨a, b⟩ : Stage3.OK13) : Polynomial Stage3.OK13) =
      (a : Polynomial Stage3.OK13) + (b : Polynomial Stage3.OK13) * C Stage3.OK13.w := by
  rw [Stage3.OK13.mk_eq_add_mul_w, map_add, map_mul, map_intCast, map_intCast]

private lemma ok13_C_w_sq_sub :
    (C Stage3.OK13.w : Polynomial Stage3.OK13) ^ 2 - C Stage3.OK13.w - 3 = 0 := by
  have h : (C Stage3.OK13.w : Polynomial Stage3.OK13) ^ 2 = C Stage3.OK13.w + 3 := by
    rw [← map_pow, Stage3.OK13.w_sq, map_add, map_ofNat]
  rw [h]; ring

theorem cuspPy_monic : cuspPy.Monic := by
  have hdeg : (C (⟨0, -1⟩ : Stage3.OK13) * X ^ 2 + C (⟨-10, 5⟩ : Stage3.OK13) * X +
      C (⟨2, -1⟩ : Stage3.OK13)).degree < (X ^ 3 : Polynomial Stage3.OK13).degree := by
    rw [degree_X_pow]; compute_degree!
  have hadd : cuspPy = X ^ 3 + (C (⟨0, -1⟩ : Stage3.OK13) * X ^ 2 +
      C (⟨-10, 5⟩ : Stage3.OK13) * X + C (⟨2, -1⟩ : Stage3.OK13)) := by
    unfold cuspPy; ring
  rw [hadd]
  exact (monic_X_pow 3).add_of_left hdeg

theorem cuspPy_natDegree : cuspPy.natDegree = 3 := by
  unfold cuspPy; compute_degree!

theorem qfPoly_cuspXy_eq : qfPoly cuspXy X 1 = cuspPy * cuspQfCofactor := by
  unfold qfPoly cuspXy cuspPy cuspQfCofactor
  simp only [ok13_C_mk_eq]
  set W : Polynomial Stage3.OK13 := C Stage3.OK13.w
  set T : Polynomial Stage3.OK13 := X
  have hW : W ^ 2 - W - 3 = 0 := ok13_C_w_sq_sub
  let Q0 : Polynomial Stage3.OK13 :=
    512 - 4711 * T + 13226 * T ^ 2 - 12659 * T ^ 3 + 3293 * T ^ 4 + 860 * T ^ 5 - 320 * T ^ 6
  let Q1 : Polynomial Stage3.OK13 :=
    -8 + 84 * T - 342 * T ^ 2 + 679 * T ^ 3 - 684 * T ^ 4 + 336 * T ^ 5 - 64 * T ^ 6
  linear_combination (Q0 + Q1 * W) * hW

private theorem f1Mon_comp_cuspZOfY_dvd : cuspPy ∣ Stage3.f1Mon.comp cuspZOfY := by
  refine ⟨C ⟨-21983, -16874⟩ * X ^ 3 + C ⟨101244, 77714⟩ * X ^ 2 +
    C ⟨-149851, -115024⟩ * X + C ⟨69979, 53716⟩, ?_⟩
  unfold Stage3.f1Mon cuspZOfY cuspPy
  simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp]
  simp only [ok13_C_mk_eq]
  set W : Polynomial Stage3.OK13 := C Stage3.OK13.w
  set T : Polynomial Stage3.OK13 := X
  have hW : W ^ 2 - W - 3 = 0 := ok13_C_w_sq_sub
  let Q0 : Polynomial Stage3.OK13 :=
    48001 - 341953 * T + 588878 * T ^ 2 - 356188 * T ^ 3 + 41839 * T ^ 4 + 27280 * T ^ 5 -
      6413 * T ^ 6
  let Q1 : Polynomial Stage3.OK13 :=
    -972 + 7425 * T - 22017 * T ^ 2 + 32125 * T ^ 3 - 24255 * T ^ 4 + 9075 * T ^ 5 - 1331 * T ^ 6
  linear_combination (Q0 + Q1 * W) * hW

private theorem cuspPy_scaled_comp_cuspYNum_dvd :
    Stage3.f1Mon ∣ cuspYNum ^ 3 + C (⟨0, -13⟩ : Stage3.OK13) * cuspYNum ^ 2 +
      C (⟨-1690, 845⟩ : Stage3.OK13) * cuspYNum + C (⟨4394, -2197⟩ : Stage3.OK13) := by
  refine ⟨C ⟨-29867, 12970⟩ * X ^ 3 + C ⟨-130420, 56636⟩ * X ^ 2 +
    C ⟨92742, -40274⟩ * X + C ⟨641680, -278655⟩, ?_⟩
  unfold Stage3.f1Mon cuspYNum
  simp only [ok13_C_mk_eq]
  set W : Polynomial Stage3.OK13 := C Stage3.OK13.w
  set T : Polynomial Stage3.OK13 := X
  have hW : W ^ 2 - W - 3 = 0 := ok13_C_w_sq_sub
  let Q0 : Polynomial Stage3.OK13 :=
    12724010 - 2957500 * T - 4249726 * T ^ 2 + 368320 * T ^ 3 + 438979 * T ^ 4 + 19530 * T ^ 5 -
      5900 * T ^ 6
  let Q1 : Polynomial Stage3.OK13 :=
    -329550 + 158015 * T + 118482 * T ^ 2 - 44429 * T ^ 3 - 17170 * T ^ 4 + 3300 * T ^ 5 +
      1000 * T ^ 6
  linear_combination (Q0 + Q1 * W) * hW

private theorem cuspYNum_comp_cuspZOfY_sub_dvd :
    cuspPy ∣ cuspYNum.comp cuspZOfY - 13 * X := by
  refine ⟨C ⟨13, 13⟩ * X + C ⟨-39, -26⟩, ?_⟩
  unfold cuspYNum cuspZOfY cuspPy
  simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp]
  simp only [ok13_C_mk_eq]
  set W : Polynomial Stage3.OK13 := C Stage3.OK13.w
  set T : Polynomial Stage3.OK13 := X
  have hW : W ^ 2 - W - 3 = 0 := ok13_C_w_sq_sub
  let Q0 : Polynomial Stage3.OK13 := 1522 - 7172 * T + 11409 * T ^ 2 - 7097 * T ^ 3 + 1507 * T ^ 4
  let Q1 : Polynomial Stage3.OK13 := 810 - 4500 * T + 8230 * T ^ 2 - 5500 * T ^ 3 + 1210 * T ^ 4
  linear_combination (Q0 + Q1 * W) * hW

private theorem cuspZOfY_scaled_comp_cuspYNum_sub_dvd :
    Stage3.f1Mon ∣ C (⟨-14, -11⟩ : Stage3.OK13) * cuspYNum ^ 2 +
      C (⟨429, 325⟩ : Stage3.OK13) * cuspYNum + C (⟨-2535, -1521⟩ : Stage3.OK13) - 169 * X := by
  refine ⟨C ⟨274, -119⟩ * X + C ⟨897, -390⟩, ?_⟩
  unfold Stage3.f1Mon cuspYNum
  simp only [ok13_C_mk_eq]
  set W : Polynomial Stage3.OK13 := C Stage3.OK13.w
  set T : Polynomial Stage3.OK13 := X
  have hW : W ^ 2 - W - 3 = 0 := ok13_C_w_sq_sub
  let Q0 : Polynomial Stage3.OK13 := 111540 - 34606 * T - 31152 * T ^ 2 + 5209 * T ^ 3 + 2560 * T ^ 4
  let Q1 : Polynomial Stage3.OK13 := -46475 + 15730 * T + 12969 * T ^ 2 - 2420 * T ^ 3 - 1100 * T ^ 4
  linear_combination (Q0 + Q1 * W) * hW

private theorem cuspZrInvPoly_mul_Zr_sub_dvd :
    Stage3.f1Mon ∣ cuspZrInvPoly * Stage3.ZrPoly - 2197 := by
  refine ⟨C ⟨3809, -559⟩ * X + C ⟨-5369, 6513⟩, ?_⟩
  unfold Stage3.f1Mon cuspZrInvPoly Stage3.ZrPoly
  simp only [ok13_C_mk_eq]
  set W : Polynomial Stage3.OK13 := C Stage3.OK13.w
  set T : Polynomial Stage3.OK13 := X
  have hW : W ^ 2 - W - 3 = 0 := ok13_C_w_sq_sub
  let Q0 : Polynomial Stage3.OK13 := -530829 + 204828 * T + 78767 * T ^ 2 - 15496 * T ^ 3 - 4797 * T ^ 4
  linear_combination Q0 * hW

private theorem XrPoly_comp_cuspZOfY_sub_dvd :
    cuspPy ∣ Stage3.XrPoly.comp cuspZOfY - cuspXy * Stage3.ZrPoly.comp cuspZOfY := by
  refine ⟨C ⟨-275821, -211718⟩ * X ^ 3 + C ⟨1142102, 876668⟩ * X ^ 2 +
    C ⟨-1420159, -1090102⟩ * X + C ⟨465569, 357370⟩, ?_⟩
  unfold Stage3.XrPoly Stage3.ZrPoly cuspZOfY cuspXy cuspPy
  simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp]
  simp only [ok13_C_mk_eq]
  set W : Polynomial Stage3.OK13 := C Stage3.OK13.w
  set T : Polynomial Stage3.OK13 := X
  have hW : W ^ 2 - W - 3 = 0 := ok13_C_w_sq_sub
  let Q0 : Polynomial Stage3.OK13 :=
    314494 - 2528031 * T + 5576105 * T ^ 2 - 3947303 * T ^ 3 + 528155 * T ^ 4 + 349994 * T ^ 5 -
      87367 * T ^ 6
  let Q1 : Polynomial Stage3.OK13 :=
    -11790 + 99773 * T - 328025 * T ^ 2 + 528851 * T ^ 3 - 436545 * T ^ 4 + 176461 * T ^ 5 -
      27665 * T ^ 6
  let Q2 : Polynomial Stage3.OK13 :=
    -1458 + 13203 * T - 46080 * T ^ 2 + 77949 * T ^ 3 - 66456 * T ^ 4 + 27423 * T ^ 5 - 4356 * T ^ 6
  linear_combination (Q0 + Q1 * W + Q2 * W ^ 2) * hW

private theorem YrPoly_comp_cuspZOfY_sub_dvd :
    cuspPy ∣ Stage3.YrPoly.comp cuspZOfY - X * Stage3.ZrPoly.comp cuspZOfY := by
  refine ⟨C ⟨19409, 14898⟩ * X ^ 2 + C ⟨-69641, -53456⟩ * X + C ⟨62439, 47931⟩, ?_⟩
  unfold Stage3.YrPoly Stage3.ZrPoly cuspZOfY cuspPy
  simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp]
  simp only [ok13_C_mk_eq]
  set W : Polynomial Stage3.OK13 := C Stage3.OK13.w
  set T : Polynomial Stage3.OK13 := X
  have hW : W ^ 2 - W - 3 = 0 := ok13_C_w_sq_sub
  let Q0 : Polynomial Stage3.OK13 :=
    42639 - 260645 * T + 257875 * T ^ 2 - 56087 * T ^ 3 - 17791 * T ^ 4 + 5555 * T ^ 5
  let Q1 : Polynomial Stage3.OK13 :=
    -972 + 6129 * T - 13926 * T ^ 2 + 14007 * T ^ 3 - 6402 * T ^ 4 + 1089 * T ^ 5
  linear_combination (Q0 + Q1 * W) * hW

/-- Exact Bézout identity in `OK13` showing that `5 + 4w` and its Galois conjugate `9 - 4w`
generate the unit ideal `(1)` in `OK13`. -/
theorem cusp_bezout_OK13 :
    (⟨-46, 20⟩ : Stage3.OK13) * ⟨5, 4⟩ - Stage3.OK13.conj ⟨5, 4⟩ = 1 := by
  decide

/-- The difference between the `Y²`-coefficients of `cuspPy` and its conjugate squares to `13`. -/
theorem cusp_trace_diff_sq_OK13 :
    ((⟨0, -1⟩ : Stage3.OK13) - Stage3.OK13.conj ⟨0, -1⟩) ^ 2 = (13 : Stage3.OK13) := by
  decide

/-! ## Section 3: Cusp Divisors `C₁, C₂` over Any Field `k` (`(13 : k) ≠ 0`) and Link to `f1Mon` -/

/-- The quotient ring `k[Y] / (cuspPy.map φ)`. -/
abbrev CuspRing {k : Type*} [Field k] (φ : Stage3.OK13 →+* k) :=
  Polynomial k ⧸ Ideal.span ({cuspPy.map φ} : Set (Polynomial k))

/-- Evaluation `k`-algebra homomorphism `QfAffRing k →ₐ[k] k[Y]/(cuspPy.map φ)` defining `C₁`. -/
noncomputable def cuspEv {k : Type*} [Field k] (φ : Stage3.OK13 →+* k) :
    QfAffRing k →ₐ[k] CuspRing φ where
  toRingHom :=
    AdjoinRoot.lift (Ideal.Quotient.mk (Ideal.span ({cuspPy.map φ} : Set (Polynomial k))))
      (Ideal.Quotient.mk _ (cuspXy.map φ)) (by
        unfold qfPolyY
        rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_add,
          Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_pow,
          Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_C]
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]
        have hmk : Ideal.Quotient.mk (Ideal.span ({cuspPy.map φ} : Set (Polynomial k)))
            (qfPoly (cuspXy.map φ) X 1) = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          have hmap := congrArg (Polynomial.mapRingHom φ) qfPoly_cuspXy_eq
          rw [map_qfPoly, map_mul] at hmap
          change qfPoly (cuspXy.map φ) (X.map φ) ((1 : Polynomial Stage3.OK13).map φ) =
            cuspPy.map φ * cuspQfCofactor.map φ at hmap
          rw [Polynomial.map_X, Polynomial.map_one] at hmap
          exact ⟨cuspQfCofactor.map φ, hmap⟩
        unfold qfPoly at hmk
        simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] at hmk
        linear_combination hmk)
  commutes' c := by
    change AdjoinRoot.lift _ _ _ (AdjoinRoot.of (qfPolyY k) (C c)) =
      Ideal.Quotient.mk _ (C c)
    simp

theorem cuspEv_affX {k : Type*} [Field k] (φ : Stage3.OK13 →+* k) :
    cuspEv φ (affX k) = Ideal.Quotient.mk _ (cuspXy.map φ) := by
  simp [cuspEv, affX]

theorem cuspEv_affY {k : Type*} [Field k] (φ : Stage3.OK13 →+* k) :
    cuspEv φ (affY k) = Ideal.Quotient.mk _ (X : Polynomial k) := by
  simp [cuspEv, affY]

theorem cuspEv_of {k : Type*} [Field k] (φ : Stage3.OK13 →+* k) (p : Polynomial k) :
    cuspEv φ (AdjoinRoot.of (qfPolyY k) p) = Ideal.Quotient.mk _ p := by
  simp [cuspEv]

theorem cuspEv_surjective {k : Type*} [Field k] (φ : Stage3.OK13 →+* k) :
    Function.Surjective (cuspEv φ) := by
  intro q
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨AdjoinRoot.of (qfPolyY k) p, cuspEv_of φ p⟩

theorem cuspEv_toAffFunc {k : Type*} [Field k] (φ : Stage3.OK13 →+* k) (d : ℕ) (v : V d k) :
    cuspEv φ (toAffFunc d v) =
      Ideal.Quotient.mk _ (evalV d (mapV d Polynomial.C v) (cuspXy.map φ) X 1) := by
  rw [toAffFunc_apply, evalV, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Algebra.smul_def, map_mul, AlgHom.commutes]
  simp only [mapV, map_mul, map_pow, cuspEv_affX, cuspEv_affY, one_pow, mul_one]
  change Ideal.Quotient.mk (Ideal.span ({cuspPy.map φ} : Set (Polynomial k))) (C (v m)) * _ = _
  rw [mul_assoc]

/-- Defining affine ideal of the cusp divisor `C₁` over `k`. -/
noncomputable def cuspIdeal1 {k : Type*} [Field k] (φ : Stage3.OK13 →+* k) : Ideal (QfAffRing k) :=
  RingHom.ker (cuspEv φ).toRingHom

theorem cuspIdeal1_ne_bot {k : Type*} [Field k] (φ : Stage3.OK13 →+* k) :
    cuspIdeal1 φ ≠ ⊥ := by
  intro hbot
  have hmem : AdjoinRoot.of (qfPolyY k) (cuspPy.map φ) ∈ cuspIdeal1 φ := by
    rw [cuspIdeal1, RingHom.mem_ker]
    change cuspEv φ (AdjoinRoot.of (qfPolyY k) (cuspPy.map φ)) = 0
    rw [cuspEv_of, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  rw [hbot, Ideal.mem_bot] at hmem
  have h1 := congrArg (affToFuncField k) hmem
  rw [affToFuncField_of, map_zero] at h1
  have h2 : algebraMap (Polynomial k) (RatFunc k) (cuspPy.map φ) = 0 :=
    (AdjoinRoot.of (qfPolyY_ratFunc k)).injective (by rwa [map_zero])
  have h3 : cuspPy.map φ = 0 := IsFractionRing.injective (Polynomial k) (RatFunc k) (by rwa [map_zero])
  exact (cuspPy_monic.map φ).ne_zero h3

/-- The effective degree-`3` cusp divisor `C₁` on `Q_f / k` associated to `φ : OK13 →+* k`. -/
noncomputable def cuspDiv1 {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (φ : Stage3.OK13 →+* k) : Div k :=
  idealDiv (cuspIdeal1 φ) (cuspIdeal1_ne_bot φ)

/-- The conjugate effective degree-`3` cusp divisor `C₂ = σ(C₁)` on `Q_f / k`. -/
noncomputable def cuspDiv2 {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (φ : Stage3.OK13 →+* k) : Div k :=
  cuspDiv1 (φ.comp Stage3.OK13.conj.toRingHom)

theorem cuspDiv1_nonneg {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (φ : Stage3.OK13 →+* k) : 0 ≤ cuspDiv1 φ :=
  idealDiv_nonneg (cuspIdeal1_ne_bot φ)

theorem cuspDiv2_nonneg {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (φ : Stage3.OK13 →+* k) : 0 ≤ cuspDiv2 φ :=
  cuspDiv1_nonneg _

theorem degDiv_cuspDiv1 {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (φ : Stage3.OK13 →+* k) : degDiv (cuspDiv1 φ) = 3 := by
  rw [cuspDiv1, degDiv_idealDiv_eq_finrank]
  let e : (QfAffRing k ⧸ cuspIdeal1 φ) ≃ₐ[k] CuspRing φ :=
    Ideal.quotientKerAlgEquivOfSurjective (cuspEv_surjective φ)
  rw [e.toLinearEquiv.finrank_eq]
  have hmon : (cuspPy.map φ).Monic := cuspPy_monic.map φ
  have hdeg : (cuspPy.map φ).natDegree = 3 := by
    rw [cuspPy_monic.natDegree_map, cuspPy_natDegree]
  have hfin : Module.finrank k (CuspRing φ) = (cuspPy.map φ).natDegree := by
    change Module.finrank k (AdjoinRoot (cuspPy.map φ)) = _
    let pb := AdjoinRoot.powerBasis hmon.ne_zero
    simpa [pb, AdjoinRoot.powerBasis_dim] using pb.finrank
  rw [hfin, hdeg]
  norm_num

theorem degDiv_cuspDiv2 {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (φ : Stage3.OK13 →+* k) : degDiv (cuspDiv2 φ) = 3 :=
  degDiv_cuspDiv1 _

/-- The cusp divisor class `[C₁ - C₂]` in `Pic0 k`. -/
noncomputable def cuspDiffPic0 {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (φ : Stage3.OK13 →+* k) : Pic0 k :=
  mkPic0 (cuspDiv1 φ - cuspDiv2 φ) (by rw [map_sub, degDiv_cuspDiv1, degDiv_cuspDiv2, sub_self])

/-- Exact polynomial criterion for vanishing on `cuspDiv1 φ`. -/
theorem mem_homSpace_cuspDiv1_iff {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (φ : Stage3.OK13 →+* k) (d : ℕ) (v : V d k) :
    v ∈ homSpace d (cuspDiv1 φ) ↔
      cuspPy.map φ ∣ evalV d (mapV d Polynomial.C v) (cuspXy.map φ) X 1 := by
  rw [cuspDiv1, mem_homSpace_idealDiv_iff, cuspIdeal1, RingHom.mem_ker]
  change cuspEv φ (toAffFunc d v) = 0 ↔ _
  rw [cuspEv_toAffFunc, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

private lemma aeval_mk_eq_mk_comp {k : Type*} [Field k] (I : Ideal (Polynomial k))
    (p q : Polynomial k) :
    Polynomial.aeval (Ideal.Quotient.mk I q) p = Ideal.Quotient.mk I (p.comp q) := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 => simp only [map_add, add_comp, ih1, ih2]
  | monomial n c =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, mul_comp, pow_comp, C_comp, X_comp]
    rfl

private lemma cuspPy_comp_yImg_dvd {k : Type*} [Field k] [h13 : Fact ((13 : k) ≠ 0)]
    (φ : Stage3.OK13 →+* k) :
    Stage3.f1Mon.map φ ∣ (cuspPy.map φ).comp (C (13 : k)⁻¹ * cuspYNum.map φ) := by
  have h13ne : (13 : k) ≠ 0 := h13.out
  have hc2 : (⟨0, -13⟩ : Stage3.OK13) = 13 * ⟨0, -1⟩ := by decide
  have hc1 : (⟨-1690, 845⟩ : Stage3.OK13) = 13 ^ 2 * ⟨-10, 5⟩ := by decide
  have hc0 : (⟨4394, -2197⟩ : Stage3.OK13) = 13 ^ 3 * ⟨2, -1⟩ := by decide
  have h13C : (13 : Polynomial k) * C (13 : k)⁻¹ = 1 := by
    rw [show (13 : Polynomial k) = C (13 : k) from rfl, ← map_mul, mul_inv_cancel₀ h13ne, map_one]
  have hmul : (13 : Polynomial k) ^ 3 * (cuspPy.map φ).comp (C (13 : k)⁻¹ * cuspYNum.map φ) =
      (cuspYNum ^ 3 + C (⟨0, -13⟩ : Stage3.OK13) * cuspYNum ^ 2 +
        C (⟨-1690, 845⟩ : Stage3.OK13) * cuspYNum + C (⟨4394, -2197⟩ : Stage3.OK13)).map φ := by
    rw [hc2, hc1, hc0]
    unfold cuspPy
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_ofNat, add_comp, mul_comp, pow_comp, C_comp, X_comp,
      map_mul, map_pow, map_ofNat]
    linear_combination (cuspYNum.map φ ^ 3 * ((13 : Polynomial k) ^ 2 * C (13 : k)⁻¹ ^ 2 +
      (13 : Polynomial k) * C (13 : k)⁻¹ + 1) +
      C (φ ⟨0, -1⟩) * cuspYNum.map φ ^ 2 * (13 : Polynomial k) *
        ((13 : Polynomial k) * C (13 : k)⁻¹ + 1) +
      C (φ ⟨-10, 5⟩) * cuspYNum.map φ * (13 : Polynomial k) ^ 2) * h13C
  rcases cuspPy_scaled_comp_cuspYNum_dvd with ⟨q, hq⟩
  refine ⟨C ((13 : k) ^ 3)⁻¹ * q.map φ, ?_⟩
  have hq_map := congrArg (Polynomial.map φ) hq
  rw [Polynomial.map_mul] at hq_map
  have hmul' := hmul.trans hq_map
  have hinv : C ((13 : k) ^ 3)⁻¹ * (13 : Polynomial k) ^ 3 = 1 := by
    rw [show (13 : Polynomial k) ^ 3 = C ((13 : k) ^ 3) from by rw [map_pow]; rfl,
      ← map_mul, inv_mul_cancel₀ (pow_ne_zero 3 h13ne), map_one]
  have hres := congrArg (fun p => C ((13 : k) ^ 3)⁻¹ * p) hmul'
  rw [← mul_assoc, hinv, one_mul] at hres
  rw [hres]; ring

private lemma cuspZOfY_comp_yImg_sub_dvd {k : Type*} [Field k] [h13 : Fact ((13 : k) ≠ 0)]
    (φ : Stage3.OK13 →+* k) :
    Stage3.f1Mon.map φ ∣ (cuspZOfY.map φ).comp (C (13 : k)⁻¹ * cuspYNum.map φ) - X := by
  have h13ne : (13 : k) ≠ 0 := h13.out
  rcases cuspZOfY_scaled_comp_cuspYNum_sub_dvd with ⟨q, hq⟩
  refine ⟨C ((13 : k) ^ 2)⁻¹ * q.map φ, ?_⟩
  have hq_map := congrArg (Polynomial.map φ) hq
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_C, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_ofNat,
    Polynomial.map_X] at hq_map
  have hc1 : (⟨429, 325⟩ : Stage3.OK13) = 13 * ⟨33, 25⟩ := by decide
  have hc0 : (⟨-2535, -1521⟩ : Stage3.OK13) = 13 ^ 2 * ⟨-15, -9⟩ := by decide
  rw [hc1, hc0] at hq_map
  simp only [map_mul, map_pow, map_ofNat] at hq_map
  have hcomp_eq : (cuspZOfY.map φ).comp (C (13 : k)⁻¹ * cuspYNum.map φ) - X =
      C ((13 : k) ^ 2)⁻¹ * (C (φ ⟨-14, -11⟩) * cuspYNum.map φ ^ 2 +
        13 * C (φ ⟨33, 25⟩) * cuspYNum.map φ + 13 ^ 2 * C (φ ⟨-15, -9⟩) - 169 * X) := by
    unfold cuspZOfY
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, add_comp, mul_comp, pow_comp, C_comp, X_comp]
    have h13C : (13 : Polynomial k) * C (13 : k)⁻¹ = 1 := by
      rw [show (13 : Polynomial k) = C (13 : k) from rfl, ← map_mul, mul_inv_cancel₀ h13ne, map_one]
    have h169C : C ((13 : k) ^ 2)⁻¹ = C (13 : k)⁻¹ ^ 2 := by rw [← map_pow, inv_pow]
    rw [h169C]
    linear_combination -(C (φ ⟨33, 25⟩) * cuspYNum.map φ * C (13 : k)⁻¹ +
      C (φ ⟨-15, -9⟩) * ((13 : Polynomial k) * C (13 : k)⁻¹ + 1) -
      X * ((13 : Polynomial k) * C (13 : k)⁻¹ + 1)) * h13C
  rw [hcomp_eq, hq_map]; ring

/-- Explicit `k`-algebra isomorphism `k[Y]/(cuspPy.map φ) ≃ₐ[k] k[z]/(Stage3.f1Mon.map φ)`
intertwining `(cuspXy, Y, 1)` with `(XrPoly/ZrPoly, YrPoly/ZrPoly, 1)` for every field `k`
with `(13 : k) ≠ 0`. -/
noncomputable def cuspQuotEquivF1 {k : Type*} [Field k] [h13 : Fact ((13 : k) ≠ 0)]
    (φ : Stage3.OK13 →+* k) :
    CuspRing φ ≃ₐ[k] (Polynomial k ⧸ Ideal.span ({Stage3.f1Mon.map φ} : Set (Polynomial k))) := by
  let Ipy := Ideal.span ({cuspPy.map φ} : Set (Polynomial k))
  let If1 := Ideal.span ({Stage3.f1Mon.map φ} : Set (Polynomial k))
  let yImg : Polynomial k ⧸ If1 := Ideal.Quotient.mk If1 (C (13 : k)⁻¹ * cuspYNum.map φ)
  let zImg : CuspRing φ := Ideal.Quotient.mk Ipy (cuspZOfY.map φ)
  have h13ne : (13 : k) ≠ 0 := h13.out
  let f : CuspRing φ →ₐ[k] (Polynomial k ⧸ If1) :=
    Ideal.Quotient.liftₐ Ipy (Polynomial.aeval yImg) (fun a ha => by
      rw [Ideal.mem_span_singleton] at ha
      rcases ha with ⟨r, rfl⟩
      rw [map_mul, aeval_mk_eq_mk_comp If1,
        (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (cuspPy_comp_yImg_dvd φ))),
        zero_mul])
  let g : (Polynomial k ⧸ If1) →ₐ[k] CuspRing φ :=
    Ideal.Quotient.liftₐ If1 (Polynomial.aeval zImg) (fun a ha => by
      rw [Ideal.mem_span_singleton] at ha
      rcases ha with ⟨r, rfl⟩
      rw [map_mul, aeval_mk_eq_mk_comp Ipy, ← Polynomial.map_comp]
      have hdvd : cuspPy.map φ ∣ (Stage3.f1Mon.comp cuspZOfY).map φ := by
        rcases f1Mon_comp_cuspZOfY_dvd with ⟨q, hq⟩
        exact ⟨q.map φ, by rw [hq, Polynomial.map_mul]⟩
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd), zero_mul])
  have hgf : g.comp f = AlgHom.id k (CuspRing φ) := by
    apply AlgHom.ext; intro u
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => simp only [map_add] at ih1 ih2 ⊢; rw [ih1, ih2]
    | monomial n c =>
      have hX : g (f (Ideal.Quotient.mk Ipy X)) = Ideal.Quotient.mk Ipy X := by
        have hfX : f (Ideal.Quotient.mk Ipy X) = yImg := by
          change Polynomial.aeval yImg X = yImg; simp
        rw [hfX]
        change Polynomial.aeval zImg (C (13 : k)⁻¹ * cuspYNum.map φ) = Ideal.Quotient.mk Ipy X
        rw [aeval_mk_eq_mk_comp Ipy, mul_comp, C_comp, ← Polynomial.map_comp,
          ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        rcases cuspYNum_comp_cuspZOfY_sub_dvd with ⟨q, hq⟩
        refine ⟨C (13 : k)⁻¹ * q.map φ, ?_⟩
        have hq_map := congrArg (Polynomial.map φ) hq
        rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_ofNat,
          Polynomial.map_X] at hq_map
        have hres := congrArg (fun r => C (13 : k)⁻¹ * r) hq_map
        have h13C : C (13 : k)⁻¹ * (13 : Polynomial k) = 1 := by
          rw [show (13 : Polynomial k) = C (13 : k) from rfl, ← map_mul, inv_mul_cancel₀ h13ne, map_one]
        rw [mul_sub, ← mul_assoc, h13C, one_mul] at hres
        rw [hres]; ring
      have hC : g (f (Ideal.Quotient.mk Ipy (C c))) = Ideal.Quotient.mk Ipy (C c) := by
        change g (f (algebraMap k (CuspRing φ) c)) = algebraMap k (CuspRing φ) c
        simp only [AlgHom.commutes]
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AlgHom.comp_apply,
        AlgHom.id_apply] at hC hX ⊢
      rw [hC, hX]
  have hfg : f.comp g = AlgHom.id k (Polynomial k ⧸ If1) := by
    apply AlgHom.ext; intro u
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => simp only [map_add] at ih1 ih2 ⊢; rw [ih1, ih2]
    | monomial n c =>
      have hX : f (g (Ideal.Quotient.mk If1 X)) = Ideal.Quotient.mk If1 X := by
        have hgX : g (Ideal.Quotient.mk If1 X) = zImg := by
          change Polynomial.aeval zImg X = zImg; simp
        rw [hgX]
        change Polynomial.aeval yImg (cuspZOfY.map φ) = Ideal.Quotient.mk If1 X
        rw [aeval_mk_eq_mk_comp If1, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
          Ideal.mem_span_singleton]
        exact cuspZOfY_comp_yImg_sub_dvd φ
      have hC : f (g (Ideal.Quotient.mk If1 (C c))) = Ideal.Quotient.mk If1 (C c) := by
        change f (g (algebraMap k (Polynomial k ⧸ If1) c)) = algebraMap k (Polynomial k ⧸ If1) c
        simp only [AlgHom.commutes]
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AlgHom.comp_apply,
        AlgHom.id_apply] at hC hX ⊢
      rw [hC, hX]
  exact AlgEquiv.ofAlgHom f g hfg hgf

/-- **Exact Bridge to `Stage3.CuspsPoly`**:
For every field `k` with `(13 : k) ≠ 0`, every `φ : OK13 →+* k`, every degree `d`, and every
homogeneous form `v : V d k`, vanishing on `cuspDiv1 φ` is equivalent to divisibility of
`evalV d (mapV d Polynomial.C v) (XrPoly.map φ) (YrPoly.map φ) (ZrPoly.map φ)` by
`Stage3.f1Mon.map φ`! -/
theorem mem_homSpace_cuspDiv1_iff_f1Mon_dvd {k : Type*} [Field k] [h13 : Fact ((13 : k) ≠ 0)]
    (φ : Stage3.OK13 →+* k) (d : ℕ) (v : V d k) :
    v ∈ homSpace d (cuspDiv1 φ) ↔
      Stage3.f1Mon.map φ ∣
        evalV d (mapV d Polynomial.C v) (Stage3.XrPoly.map φ) (Stage3.YrPoly.map φ)
          (Stage3.ZrPoly.map φ) := by
  let Ipy := Ideal.span ({cuspPy.map φ} : Set (Polynomial k))
  let If1 := Ideal.span ({Stage3.f1Mon.map φ} : Set (Polynomial k))
  let e := cuspQuotEquivF1 φ
  have h13ne : (13 : k) ≠ 0 := h13.out
  have hZr_unit : IsUnit (Ideal.Quotient.mk If1 (Stage3.ZrPoly.map φ)) := by
    rw [isUnit_iff_exists_inv]
    refine ⟨Ideal.Quotient.mk If1 (C ((13 : k) ^ 3)⁻¹ * cuspZrInvPoly.map φ), ?_⟩
    rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk If1), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    rcases cuspZrInvPoly_mul_Zr_sub_dvd with ⟨q, hq⟩
    refine ⟨C ((13 : k) ^ 3)⁻¹ * q.map φ, ?_⟩
    have hq_map := congrArg (Polynomial.map φ) hq
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_ofNat] at hq_map
    have hres := congrArg (fun r => C ((13 : k) ^ 3)⁻¹ * r) hq_map
    have h2197 : (2197 : Polynomial k) = C ((13 : k) ^ 3) := by
      rw [show (2197 : Polynomial k) = C (2197 : k) from rfl]; congr 1; norm_num
    have hinv : C ((13 : k) ^ 3)⁻¹ * (2197 : Polynomial k) = 1 := by
      rw [h2197, ← map_mul, inv_mul_cancel₀ (pow_ne_zero 3 h13ne), map_one]
    rw [mul_sub, hinv] at hres
    linear_combination hres
  have he_symm_mk : ∀ p : Polynomial k,
      e.symm (Ideal.Quotient.mk If1 p) = Ideal.Quotient.mk Ipy (p.comp (cuspZOfY.map φ)) := fun p => by
    change Polynomial.aeval (Ideal.Quotient.mk Ipy (cuspZOfY.map φ)) p = _
    exact aeval_mk_eq_mk_comp Ipy p (cuspZOfY.map φ)
  have hX_rel : e (Ideal.Quotient.mk Ipy (cuspXy.map φ)) * Ideal.Quotient.mk If1 (Stage3.ZrPoly.map φ) =
      Ideal.Quotient.mk If1 (Stage3.XrPoly.map φ) := by
    apply e.symm.injective
    rw [map_mul, AlgEquiv.symm_apply_apply, he_symm_mk, he_symm_mk, ← map_mul,
      ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    rcases XrPoly_comp_cuspZOfY_sub_dvd with ⟨q, hq⟩
    refine ⟨-q.map φ, ?_⟩
    have hq_map := congrArg (Polynomial.map φ) hq
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_comp,
      Polynomial.map_comp] at hq_map
    rw [mul_neg, ← hq_map]; ring
  have hY_rel : e (Ideal.Quotient.mk Ipy X) * Ideal.Quotient.mk If1 (Stage3.ZrPoly.map φ) =
      Ideal.Quotient.mk If1 (Stage3.YrPoly.map φ) := by
    apply e.symm.injective
    rw [map_mul, AlgEquiv.symm_apply_apply, he_symm_mk, he_symm_mk, ← map_mul,
      ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    rcases YrPoly_comp_cuspZOfY_sub_dvd with ⟨q, hq⟩
    refine ⟨-q.map φ, ?_⟩
    have hq_map := congrArg (Polynomial.map φ) hq
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_comp, Polynomial.map_comp] at hq_map
    rw [mul_neg, ← hq_map]; ring
  have heval_rel :
      e (Ideal.Quotient.mk Ipy (evalV d (mapV d Polynomial.C v) (cuspXy.map φ) X 1)) *
        (Ideal.Quotient.mk If1 (Stage3.ZrPoly.map φ)) ^ d =
      Ideal.Quotient.mk If1
        (evalV d (mapV d Polynomial.C v) (Stage3.XrPoly.map φ) (Stage3.YrPoly.map φ)
          (Stage3.ZrPoly.map φ)) := by
    simp only [evalV, mapV, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hdeg : m.1.1 + m.1.2.1 + m.1.2.2 = d := m.2.1
    simp only [map_mul, map_pow, one_pow, mul_one]
    have hC : e (Ideal.Quotient.mk Ipy (C (v m))) = Ideal.Quotient.mk If1 (C (v m)) := by
      change e (algebraMap k (CuspRing φ) (v m)) = algebraMap k (Polynomial k ⧸ If1) (v m)
      exact e.commutes (v m)
    have hzpow : (Ideal.Quotient.mk If1 (Stage3.ZrPoly.map φ)) ^ d =
        (Ideal.Quotient.mk If1 (Stage3.ZrPoly.map φ)) ^ m.1.1 *
        (Ideal.Quotient.mk If1 (Stage3.ZrPoly.map φ)) ^ m.1.2.1 *
        (Ideal.Quotient.mk If1 (Stage3.ZrPoly.map φ)) ^ m.1.2.2 := by
      rw [← pow_add, ← pow_add, hdeg]
    rw [hC, hzpow]
    calc Ideal.Quotient.mk If1 (C (v m)) * e (Ideal.Quotient.mk Ipy (cuspXy.map φ)) ^ m.1.1 *
            e (Ideal.Quotient.mk Ipy X) ^ m.1.2.1 *
            ((Ideal.Quotient.mk If1 (Stage3.ZrPoly.map φ)) ^ m.1.1 *
             (Ideal.Quotient.mk If1 (Stage3.ZrPoly.map φ)) ^ m.1.2.1 *
             (Ideal.Quotient.mk If1 (Stage3.ZrPoly.map φ)) ^ m.1.2.2)
        = Ideal.Quotient.mk If1 (C (v m)) *
            (e (Ideal.Quotient.mk Ipy (cuspXy.map φ)) * Ideal.Quotient.mk If1 (Stage3.ZrPoly.map φ)) ^ m.1.1 *
            (e (Ideal.Quotient.mk Ipy X) * Ideal.Quotient.mk If1 (Stage3.ZrPoly.map φ)) ^ m.1.2.1 *
            (Ideal.Quotient.mk If1 (Stage3.ZrPoly.map φ)) ^ m.1.2.2 := by
          rw [mul_pow, mul_pow]; ring
      _ = Ideal.Quotient.mk If1 (C (v m)) *
            Ideal.Quotient.mk If1 (Stage3.XrPoly.map φ) ^ m.1.1 *
            Ideal.Quotient.mk If1 (Stage3.YrPoly.map φ) ^ m.1.2.1 *
            Ideal.Quotient.mk If1 (Stage3.ZrPoly.map φ) ^ m.1.2.2 := by
          rw [hX_rel, hY_rel]
  rw [mem_homSpace_cuspDiv1_iff, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
    ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change Ideal.Quotient.mk Ipy _ = 0 ↔ Ideal.Quotient.mk If1 _ = 0
  rw [← heval_rel, (hZr_unit.pow d).mul_left_eq_zero, map_eq_zero_iff e e.injective]

/-! ## Section 4: Universal Non-Vanishing & Good-Reduction Specialization -/

theorem cuspDiv1_ne_cuspDiv2 {k : Type*} [Field k] [h13 : Fact ((13 : k) ≠ 0)]
    (φ : Stage3.OK13 →+* k) : cuspDiv1 φ ≠ cuspDiv2 φ := by
  intro heq
  have hideal : cuspIdeal1 φ = cuspIdeal1 (φ.comp Stage3.OK13.conj.toRingHom) :=
    idealDiv_injective (cuspIdeal1_ne_bot φ) (cuspIdeal1_ne_bot _) heq
  have hmem : AdjoinRoot.of (qfPolyY k) (cuspPy.map (φ.comp Stage3.OK13.conj.toRingHom)) ∈
      cuspIdeal1 φ := by
    rw [hideal, cuspIdeal1, RingHom.mem_ker]
    change cuspEv (φ.comp Stage3.OK13.conj.toRingHom)
      (AdjoinRoot.of (qfPolyY k) (cuspPy.map (φ.comp Stage3.OK13.conj.toRingHom))) = 0
    rw [cuspEv_of, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  rw [cuspIdeal1, RingHom.mem_ker] at hmem
  have hdvd : cuspPy.map φ ∣ cuspPy.map (φ.comp Stage3.OK13.conj.toRingHom) := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    change cuspEv φ (AdjoinRoot.of (qfPolyY k) (cuspPy.map (φ.comp Stage3.OK13.conj.toRingHom))) = 0 at hmem
    rwa [cuspEv_of] at hmem
  have hdiff_dvd : cuspPy.map φ ∣
      cuspPy.map (φ.comp Stage3.OK13.conj.toRingHom) - cuspPy.map φ :=
    dvd_sub hdvd dvd_rfl
  have hdiff0 : cuspPy.map (φ.comp Stage3.OK13.conj.toRingHom) - cuspPy.map φ = 0 := by
    by_contra hne
    have hdeg_le : (cuspPy.map φ).natDegree ≤
        (cuspPy.map (φ.comp Stage3.OK13.conj.toRingHom) - cuspPy.map φ).natDegree :=
      Polynomial.natDegree_le_of_dvd hdiff_dvd hne
    have hdeg_py : (cuspPy.map φ).natDegree = 3 := by
      rw [cuspPy_monic.natDegree_map, cuspPy_natDegree]
    have hdiff_lt : (cuspPy.map (φ.comp Stage3.OK13.conj.toRingHom) - cuspPy.map φ).natDegree < 3 := by
      unfold cuspPy
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X]
      have hcancel : (X ^ 3 + C ((φ.comp Stage3.OK13.conj.toRingHom) ⟨0, -1⟩) * X ^ 2 +
            C ((φ.comp Stage3.OK13.conj.toRingHom) ⟨-10, 5⟩) * X +
            C ((φ.comp Stage3.OK13.conj.toRingHom) ⟨2, -1⟩)) -
          (X ^ 3 + C (φ ⟨0, -1⟩) * X ^ 2 + C (φ ⟨-10, 5⟩) * X + C (φ ⟨2, -1⟩)) =
          C ((φ.comp Stage3.OK13.conj.toRingHom) ⟨0, -1⟩ - φ ⟨0, -1⟩) * X ^ 2 +
          C ((φ.comp Stage3.OK13.conj.toRingHom) ⟨-10, 5⟩ - φ ⟨-10, 5⟩) * X +
          C ((φ.comp Stage3.OK13.conj.toRingHom) ⟨2, -1⟩ - φ ⟨2, -1⟩) := by
        simp only [map_sub]; ring
      rw [hcancel]
      have hle2 : (C ((φ.comp Stage3.OK13.conj.toRingHom) ⟨0, -1⟩ - φ ⟨0, -1⟩) * X ^ 2 +
          C ((φ.comp Stage3.OK13.conj.toRingHom) ⟨-10, 5⟩ - φ ⟨-10, 5⟩) * X +
          C ((φ.comp Stage3.OK13.conj.toRingHom) ⟨2, -1⟩ - φ ⟨2, -1⟩)).natDegree ≤ 2 := by
        compute_degree!
      omega
    omega
  have hc2 := congrArg (fun p : Polynomial k => p.coeff 2) (sub_eq_zero.mp hdiff0)
  have heval_c2 : ∀ ψ : Stage3.OK13 →+* k, (cuspPy.map ψ).coeff 2 = ψ ⟨0, -1⟩ := fun ψ => by
    unfold cuspPy
    simp [coeff_X_pow]
  rw [heval_c2, heval_c2] at hc2
  have h13zero : (13 : k) = 0 := by
    have hsq := congrArg φ cusp_trace_diff_sq_OK13
    simp only [map_pow, map_sub, map_ofNat] at hsq
    have hsub0 : φ ⟨0, -1⟩ - φ (Stage3.OK13.conj ⟨0, -1⟩) = 0 := sub_eq_zero.mpr hc2.symm
    rw [hsub0, zero_pow (by omega)] at hsq
    exact hsq.symm
  exact h13.out h13zero

/-- If `φ(5 + 4w) ≠ 0`, then `cuspDiv1 φ` is NON-COLLINEAR (`homSpace 1 (cuspDiv1 φ) = ⊥`). -/
theorem homSpace_one_cuspDiv1_eq_bot_of_ne_zero {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (φ : Stage3.OK13 →+* k) (h54 : φ ⟨5, 4⟩ ≠ 0) :
    homSpace 1 (cuspDiv1 φ) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ℓ hℓ
  rw [mem_homSpace_cuspDiv1_iff] at hℓ
  let mX : ReducedMon 1 := ⟨(1, 0, 0), ⟨rfl, by omega⟩⟩
  let mY : ReducedMon 1 := ⟨(0, 1, 0), ⟨rfl, by omega⟩⟩
  let mZ : ReducedMon 1 := ⟨(0, 0, 1), ⟨rfl, by omega⟩⟩
  have huniv : (Finset.univ : Finset (ReducedMon 1)) = {mX, mY, mZ} := by
    ext m
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases m with ⟨⟨a, b, c⟩, hm⟩
    have h1 : a + b + c = 1 := hm.1
    have hcases : (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨
        (a = 0 ∧ b = 0 ∧ c = 1) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  have hXY : mX ≠ mY := by intro h; exact absurd (congrArg (fun m => m.1.1) h) (by decide)
  have hXZ : mX ≠ mZ := by intro h; exact absurd (congrArg (fun m => m.1.1) h) (by decide)
  have hYZ : mY ≠ mZ := by intro h; exact absurd (congrArg (fun m => m.1.2.1) h) (by decide)
  have hev : evalV 1 (mapV 1 Polynomial.C ℓ) (cuspXy.map φ) X 1 =
      C (ℓ mX) * cuspXy.map φ + C (ℓ mY) * X + C (ℓ mZ) := by
    rw [evalV, huniv, Finset.sum_insert (by simp [hXY, hXZ]), Finset.sum_pair hYZ]
    simp [mapV, mX, mY, mZ]; ring
  rw [hev] at hℓ
  have hpoly0 : C (ℓ mX) * cuspXy.map φ + C (ℓ mY) * X + C (ℓ mZ) = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hℓ hne
    have hdeg_py : (cuspPy.map φ).natDegree = 3 := by
      rw [cuspPy_monic.natDegree_map, cuspPy_natDegree]
    have hdeg_xy : (cuspXy.map φ).natDegree ≤ 2 := by
      unfold cuspXy
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X]
      compute_degree!
    have hdeg_lin : (C (ℓ mX) * cuspXy.map φ + C (ℓ mY) * X + C (ℓ mZ)).natDegree ≤ 2 := by
      have h1 : (C (ℓ mX) * cuspXy.map φ).natDegree ≤ 2 :=
        le_trans (natDegree_C_mul_le _ _) hdeg_xy
      have h2 : (C (ℓ mY) * X).natDegree ≤ 1 := by compute_degree!
      have h3 : (C (ℓ mZ) : Polynomial k).natDegree ≤ 0 := by compute_degree!
      exact le_trans (natDegree_add_le _ _) (max_le (le_trans (natDegree_add_le _ _)
        (max_le h1 (by omega))) (by omega))
    omega
  have hc2 := congrArg (fun p : Polynomial k => p.coeff 2) hpoly0
  have hxy2 : (cuspXy.map φ).coeff 2 = -φ ⟨5, 4⟩ := by
    unfold cuspXy
    have hneg : (⟨-5, -4⟩ : Stage3.OK13) = -⟨5, 4⟩ := by decide
    rw [hneg]
    simp [coeff_X_pow]
  simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_zero, hxy2] at hc2
  norm_num at hc2
  have hℓX : ℓ mX = 0 := hc2.resolve_right h54
  rw [hℓX, map_zero, zero_mul, zero_add] at hpoly0
  have hc1 := congrArg (fun p : Polynomial k => p.coeff 1) hpoly0
  have hc0 := congrArg (fun p : Polynomial k => p.coeff 0) hpoly0
  simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at hc1 hc0
  norm_num at hc1 hc0
  funext m
  have hm : m ∈ ({mX, mY, mZ} : Finset (ReducedMon 1)) := huniv ▸ Finset.mem_univ m
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact hℓX
  · exact hc1
  · exact hc0

/-- **Universal Non-Vanishing of `[C₁ - C₂]`**:
For EVERY field `k` with `(13 : k) ≠ 0` and EVERY ring homomorphism `φ : OK13 →+* k`,
`cuspDiffPic0 φ ≠ 0` in `Pic0 k`! -/
theorem cusp_diff_ne_zero_of_hom {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (φ : Stage3.OK13 →+* k) : cuspDiffPic0 φ ≠ 0 := by
  have hdisj : φ ⟨5, 4⟩ ≠ 0 ∨ φ (Stage3.OK13.conj ⟨5, 4⟩) ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have h1 := congrArg φ cusp_bezout_OK13
    rw [map_sub, map_mul, map_one, hboth.1, hboth.2, mul_zero, sub_zero] at h1
    exact zero_ne_one h1
  rcases hdisj with h1 | h2
  · exact noncollinear_deg3_ne_zero (cuspDiv1_nonneg φ) (cuspDiv2_nonneg φ)
      (degDiv_cuspDiv1 φ) (degDiv_cuspDiv2 φ)
      (homSpace_one_cuspDiv1_eq_bot_of_ne_zero φ h1) (cuspDiv1_ne_cuspDiv2 φ)
  · intro h0
    have hneg : mkPic0 (cuspDiv2 φ - cuspDiv1 φ) (by
        rw [map_sub, degDiv_cuspDiv2, degDiv_cuspDiv1, sub_self]) = 0 := by
      have h1 : -(cuspDiffPic0 φ) = 0 := by rw [h0, neg_zero]
      rw [cuspDiffPic0, ← mkPic0_neg] at h1
      simpa only [neg_sub] using h1
    exact noncollinear_deg3_ne_zero (cuspDiv2_nonneg φ) (cuspDiv1_nonneg φ)
      (degDiv_cuspDiv2 φ) (degDiv_cuspDiv1 φ)
      (homSpace_one_cuspDiv1_eq_bot_of_ne_zero (φ.comp Stage3.OK13.conj.toRingHom) h2)
      (cuspDiv1_ne_cuspDiv2 φ).symm hneg

private lemma redDiv_OK13_cuspDiv1_of_aut {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (φ : Stage3.OK13 →+* k) (σ : Stage3.OK13 ≃+* Stage3.OK13) :
    redDiv_OK13 φ (cuspDiv1 (Stage3.K13.ofOK.comp σ.toRingHom)) =
      cuspDiv1 (φ.comp σ.toRingHom) := by
  have hnn := cuspDiv1_nonneg (Stage3.K13.ofOK.comp σ.toRingHom)
  rw [redDiv_OK13, specDiv_of_nonneg (R := Stage3.OK13) φ hnn]
  apply eq_of_homSpace_six_le (specEff_nonneg (R := Stage3.OK13) φ hnn) (cuspDiv1_nonneg _)
  · rw [degDiv_specEff (R := Stage3.OK13) φ hnn, degDiv_cuspDiv1]
  · exact degDiv_cuspDiv1 _
  · rw [← specSubspace_homSpace_eq (R := Stage3.OK13) φ (d := 6) hnn
      (by rw [degDiv_cuspDiv1]; norm_num)]
    apply Submodule.span_le.mpr
    rintro w ⟨wR, hwR_mem, rfl⟩
    change mapV 6 (algebraMap Stage3.OK13 Stage3.K13) wR ∈
      homSpace 6 (cuspDiv1 (Stage3.K13.ofOK.comp σ.toRingHom)) at hwR_mem
    change mapV 6 φ wR ∈ homSpace 6 (cuspDiv1 (φ.comp σ.toRingHom))
    rw [mem_homSpace_cuspDiv1_iff] at hwR_mem ⊢
    let PyR : Polynomial Stage3.OK13 := cuspPy.map σ.toRingHom
    let XyR : Polynomial Stage3.OK13 := cuspXy.map σ.toRingHom
    let PR : Polynomial Stage3.OK13 := evalV 6 (mapV 6 Polynomial.C wR) XyR X 1
    have hPyR_mon : PyR.Monic := cuspPy_monic.map σ.toRingHom
    have hmap_K : PR.map Stage3.K13.ofOK =
        evalV 6 (mapV 6 Polynomial.C (mapV 6 Stage3.K13.ofOK wR))
          (cuspXy.map (Stage3.K13.ofOK.comp σ.toRingHom)) X 1 := by
      simp only [PR, evalV, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, mapV, XyR, Polynomial.map_map]
    have hmap_k : PR.map φ =
        evalV 6 (mapV 6 Polynomial.C (mapV 6 φ wR))
          (cuspXy.map (φ.comp σ.toRingHom)) X 1 := by
      simp only [PR, evalV, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, mapV, XyR, Polynomial.map_map]
    have hPy_K : PyR.map Stage3.K13.ofOK = cuspPy.map (Stage3.K13.ofOK.comp σ.toRingHom) := by
      simp [PyR, Polynomial.map_map]
    have hPy_k : PyR.map φ = cuspPy.map (φ.comp σ.toRingHom) := by
      simp [PyR, Polynomial.map_map]
    have hwR_K : PyR.map Stage3.K13.ofOK ∣ PR.map Stage3.K13.ofOK := by
      rw [hPy_K, hmap_K]
      exact hwR_mem
    have hmodK : (Polynomial.modByMonic PR PyR).map Stage3.K13.ofOK = 0 := by
      rw [Polynomial.map_modByMonic Stage3.K13.ofOK hPyR_mon,
        Polynomial.modByMonic_eq_zero_iff_dvd (hPyR_mon.map Stage3.K13.ofOK)]
      exact hwR_K
    have hmodR : Polynomial.modByMonic PR PyR = 0 :=
      Polynomial.map_injective Stage3.K13.ofOK Stage3.K13.ofOK_injective (by rwa [Polynomial.map_zero])
    have hdvdR : PyR ∣ PR := (Polynomial.modByMonic_eq_zero_iff_dvd hPyR_mon).mp hmodR
    rcases hdvdR with ⟨Q, hQ⟩
    rw [← hPy_k, ← hmap_k, hQ, Polynomial.map_mul]
    exact dvd_mul_right _ _

/-- Exact good-reduction specialization of `cuspDiv1`: `redDiv_OK13 φ C₁ = C₁(φ)`. -/
theorem redDiv_OK13_cuspDiv1 {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (φ : Stage3.OK13 →+* k) :
    redDiv_OK13 φ (cuspDiv1 Stage3.K13.ofOK) = cuspDiv1 φ :=
  redDiv_OK13_cuspDiv1_of_aut φ (RingEquiv.refl Stage3.OK13)

/-- Exact good-reduction specialization of `cuspDiv2`: `redDiv_OK13 φ C₂ = C₂(φ)`. -/
theorem redDiv_OK13_cuspDiv2 {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (φ : Stage3.OK13 →+* k) :
    redDiv_OK13 φ (cuspDiv2 Stage3.K13.ofOK) = cuspDiv2 φ :=
  redDiv_OK13_cuspDiv1_of_aut φ Stage3.OK13.conj

/-- Exact good-reduction specialization of `[C₁ - C₂]`:
`redPic0_OK13 φ [C₁ - C₂] = [C₁(φ) - C₂(φ)]`. -/
theorem redPic0_OK13_cuspDiffPic0 {k : Type*} [Field k] [Fact ((13 : k) ≠ 0)]
    (φ : Stage3.OK13 →+* k) :
    redPic0_OK13 φ (cuspDiffPic0 Stage3.K13.ofOK) = cuspDiffPic0 φ := by
  rw [redPic0_OK13, cuspDiffPic0, specPic0_mkPic0, cuspDiffPic0]
  have hdiv : specDiv Stage3.OK13 φ (cuspDiv1 Stage3.K13.ofOK - cuspDiv2 Stage3.K13.ofOK) =
      cuspDiv1 φ - cuspDiv2 φ := by
    rw [map_sub]
    exact congrArg₂ (· - ·) (redDiv_OK13_cuspDiv1 φ) (redDiv_OK13_cuspDiv2 φ)
  congr 1

/-- In `Pic0 K13`, the cusp divisor difference `[C₁ - C₂]` is nonzero. -/
theorem cusp_diff_ne_zero_K13 : cuspDiffPic0 Stage3.K13.ofOK ≠ 0 :=
  cusp_diff_ne_zero_of_hom Stage3.K13.ofOK

instance fact_thirteen_ne_zero_F49 : Fact ((13 : Stage3.F49) ≠ 0) := ⟨by decide⟩

/-- Modulo `7` (in `Pic0 F49`), the reduced cusp difference `[C₁ - C₂]` is nonzero. -/
theorem cusp_diff_ne_zero_F49 :
    redPic0_OK13 Stage3.F49.toF49 (cuspDiffPic0 Stage3.K13.ofOK) ≠ 0 := by
  rw [redPic0_OK13_cuspDiffPic0]
  exact cusp_diff_ne_zero_of_hom Stage3.F49.toF49

/-- **Good-Prime Cusp Non-Vanishing (`cusp_diff_ne_zero_mod_good_prime`)**:
For EVERY nonzero prime ideal `𝔮` of `OK13` not containing `13` (in particular `(7)` and
every prime above `3`), the reduced cusp divisor difference `[C₁ - C₂]` is **nonzero**
in `Pic0 (OK13 ⧸ 𝔮)`! -/
theorem cusp_diff_ne_zero_mod_good_prime
    (q : Ideal Stage3.OK13) [q.IsPrime] (hq_ne : q ≠ ⊥) (h13 : (13 : Stage3.OK13) ∉ q) :
    letI : q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hq_ne inferInstance
    letI : Field (Stage3.OK13 ⧸ q) := Ideal.Quotient.field q
    letI : Fact ((13 : Stage3.OK13 ⧸ q) ≠ 0) := fact_thirteen_ne_zero_OK13_quot q h13
    redPic0_OK13_quot q hq_ne h13 (cuspDiffPic0 Stage3.K13.ofOK) ≠ 0 := by
  let _ : q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hq_ne inferInstance
  let _ : Field (Stage3.OK13 ⧸ q) := Ideal.Quotient.field q
  let _ : Fact ((13 : Stage3.OK13 ⧸ q) ≠ 0) := fact_thirteen_ne_zero_OK13_quot q h13
  change redPic0_OK13 (Ideal.Quotient.mk q) (cuspDiffPic0 Stage3.K13.ofOK) ≠ 0
  rw [redPic0_OK13_cuspDiffPic0]
  exact cusp_diff_ne_zero_of_hom (Ideal.Quotient.mk q)

/-- **Good-Prime Cusp Non-Vanishing over Any Extension Field**:
For EVERY nonzero prime ideal `𝔮` of `OK13` not containing `13` and EVERY field extension
`ψ : (OK13 ⧸ 𝔮) →+* L`, the image of `[C₁ - C₂]` is **nonzero** in `Pic0 L`! -/
theorem cusp_diff_ne_zero_mod_good_prime_ext
    (q : Ideal Stage3.OK13) [q.IsPrime] (hq_ne : q ≠ ⊥) (h13 : (13 : Stage3.OK13) ∉ q)
    {L : Type*} [Field L]
    (ψ : (Stage3.OK13 ⧸ q) →+* L) :
    letI : q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hq_ne inferInstance
    letI : Field (Stage3.OK13 ⧸ q) := Ideal.Quotient.field q
    letI : Fact ((13 : Stage3.OK13 ⧸ q) ≠ 0) := fact_thirteen_ne_zero_OK13_quot q h13
    letI : Fact ((13 : L) ≠ 0) := ⟨by
      have h := fact_thirteen_ne_zero_OK13_quot q h13
      intro h0
      exact h.out (ψ.injective (by rw [map_ofNat, map_zero]; exact h0))⟩
    mapPic0 ψ (redPic0_OK13_quot q hq_ne h13 (cuspDiffPic0 Stage3.K13.ofOK)) ≠ 0 := by
  let _ : q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hq_ne inferInstance
  let _ : Field (Stage3.OK13 ⧸ q) := Ideal.Quotient.field q
  let _ : Fact ((13 : Stage3.OK13 ⧸ q) ≠ 0) := fact_thirteen_ne_zero_OK13_quot q h13
  let _ : Fact ((13 : L) ≠ 0) := ⟨by
    have h := fact_thirteen_ne_zero_OK13_quot q h13
    intro h0
    exact h.out (ψ.injective (by rw [map_ofNat, map_zero]; exact h0))⟩
  change mapPic0 ψ (specPic0 Stage3.OK13 (Ideal.Quotient.mk q) (cuspDiffPic0 Stage3.K13.ofOK)) ≠ 0
  rw [← specPic0_comp_mapPic0 (R := Stage3.OK13) (Ideal.Quotient.mk q) ψ]
  change redPic0_OK13 (ψ.comp (Ideal.Quotient.mk q)) (cuspDiffPic0 Stage3.K13.ofOK) ≠ 0
  rw [redPic0_OK13_cuspDiffPic0]
  exact cusp_diff_ne_zero_of_hom (ψ.comp (Ideal.Quotient.mk q))

end Stage2
end BdmtvSplitCartan13
