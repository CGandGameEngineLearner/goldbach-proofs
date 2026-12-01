import Lib.General.NumberTheory.CoefficientRings
import Mathlib.GroupTheory.Sylow
import New.Congruences.BrumerStark.CMRayRegulator
import New.Congruences.BrumerStark.DyadicLayerIndex
import New.Congruences.BrumerStark.SmoothedRegulatorMinus
import New.Congruences.FirstOrder.RitterWeissLayerGroup
import New.Congruences.FirstOrder.RitterWeissMinusCoefficients

/-!
# Brumer–Stark Node H5: Actual Consumer Callers for `CMRayRegulator`, `DyadicLayerIndex`, and `ℤ_[p]`-Base Change

This file wires `SmoothedRegulatorMinus` and `AnalyticClassNumberMinus` directly into the actual
consumers on the dyadic and odd-prime Brumer–Stark paths:

1. **General `ℤ_[p]`-base-change length and cardinality for finite abelian groups (ALL primes `p`,
   including `p = 2`):**
   * `New.BrumerStark.natCard_residueField_padicInt`: `Nat.card (IsLocalRing.ResidueField ℤ_[p]) = p`.
   * `New.BrumerStark.length_padicInt_tensor_finite_eq_factorization`:
     `Module.length ℤ_[p] (ℤ_[p] ⊗[ℤ] Q) = ((Nat.card Q).factorization p : ℕ∞)`.
   * `New.BrumerStark.card_padicInt_tensor_finite_eq_pow_factorization`:
     `Nat.card (ℤ_[p] ⊗[ℤ] Q) = p ^ (Nat.card Q).factorization p`.
2. **Actual consumer caller of `CMRayRegulator.cm_cone_card_of_smoothed_class_formula`:**
   * `New.BrumerStark.cm_cone_card_eq_smoothed_depleted_L_zero`: discharges `x`, `hreg`, and
     `hformula` of `CMRayRegulator.cm_cone_card_of_smoothed_class_formula` unconditionally for EVERY
     finite abelian CM extension `H / F`, EVERY Galois-stable finite `B`, and EVERY unramified
     smoothing set `T_F` disjoint from `B` with torsion-free `smoothUnits H T_H`.
3. **Actual dyadic cyclotomic-layer H5 caller (`DyadicLayerIndex` + `RitterWeissMinusCoefficients`):**
   * `New.BrumerStark.dyadic_layer_fixed_cone_card_and_length_eq`: combines
     `DyadicLayerIndex.dyadic_layer_fixed_cone_class_number`,
     `SmoothedRegulatorMinus.cm_smoothed_depleted_regulator_and_card_formula`, and
     `RitterWeissMinusCoefficients.minusModuleCoefficientLinear` on `H = layerField 2 E b` to give
     the exact analytic formula for `Nat.card (M ⧸ normImage c M)`,
     `Nat.card (minusGroupRing ℤ_[2] G c ⊗[ℤ[G]] M)`, and
     `Module.length ℤ_[2] (minusGroupRing ℤ_[2] G c ⊗[ℤ[G]] M)`.
-/

noncomputable section

open Finset IsDedekindDomain Matrix Module NumberField Real Subgroup
open New.OddPart.RitterWeiss.Tate New.BrumerStark.CMRay
open scoped Classical NumberField TensorProduct MonoidAlgebra DiscreteCoefficients Pointwise

namespace New.BrumerStark

/-! ### 1. Exact `ℤ_[p]`-length and cardinality of `ℤ_[p] ⊗[ℤ] Q` for any finite abelian group `Q` -/

section PadicTensorFinite

/-- Residue-field cardinality of `ℤ_[p]` equals `p`. -/
lemma natCard_residueField_padicInt (p : ℕ) [Fact p.Prime] :
    Nat.card (IsLocalRing.ResidueField ℤ_[p]) = p := by
  rw [Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_zmod]

/-- **Exact `ℤ_[p]`-length of `ℤ_[p] ⊗[ℤ] Q` for any finite abelian group `Q`:**
`Module.length ℤ_[p] (ℤ_[p] ⊗[ℤ] Q) = ((Nat.card Q).factorization p : ℕ∞)`. -/
theorem length_padicInt_tensor_finite_eq_factorization (p : ℕ) [Fact p.Prime]
    (Q : Type) [AddCommGroup Q] [Finite Q] :
    Module.length ℤ_[p] (ℤ_[p] ⊗[ℤ] Q) = ((Nat.card Q).factorization p : ℕ∞) := by
  have hp : p.Prime := Fact.out
  let _ : New.ThePrime p := @New.ThePrime.mk p ⟨hp⟩
  suffices h : ∀ n : ℕ, ∀ (M : Type) [AddCommGroup M] [Finite M], Nat.card M = n →
      Module.length ℤ_[p] (ℤ_[p] ⊗[ℤ] M) = (n.factorization p : ℕ∞) from
    h (Nat.card Q) Q rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M _ _ hcard
    have hpos : 0 < n := hcard ▸ Nat.card_pos
    by_cases hn1 : n = 1
    · subst hn1
      have : Subsingleton M := (Nat.card_eq_one_iff_unique.1 hcard).1
      have : Subsingleton (ℤ_[p] ⊗[ℤ] M) := by
        refine ⟨fun x y ↦ ?_⟩
        have hx : x = 0 := by
          induction x using TensorProduct.inductionOn with
          | tmul r m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
          | add a b ha hb => rw [ha, hb, add_zero]
        have hy : y = 0 := by
          induction y using TensorProduct.inductionOn with
          | tmul r m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
          | add a b ha hb => rw [ha, hb, add_zero]
        exact hx.trans hy.symm
      rw [Module.length_eq_zero_iff.2 inferInstance]
      simp
    · obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hn1
      let _ : Fact q.Prime := ⟨hq_prime⟩
      let _ : Fintype (Multiplicative M) := Fintype.ofFinite _
      have hq_card : q ∣ Fintype.card (Multiplicative M) := by
        rw [← Nat.card_eq_fintype_card, Nat.card_congr Multiplicative.toAdd, hcard]; exact hq_dvd
      obtain ⟨x_mul, hx_ord⟩ := exists_prime_orderOf_dvd_card q hq_card
      let x : M := Multiplicative.toAdd x_mul
      have hx_addOrd : addOrderOf x = q := hx_ord
      let K : Submodule ℤ M := (AddSubgroup.zmultiples x).toIntSubmodule
      let φ : ℤ →ₗ[ℤ] K :=
        { toFun := fun k ↦ ⟨k • x, k, rfl⟩
          map_add' := fun a b ↦ Subtype.ext (add_smul a b x)
          map_smul' := fun r a ↦ Subtype.ext (mul_smul r a x) }
      have hφ_surj : Function.Surjective φ := fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩
      have hφ_ker : LinearMap.ker φ = Ideal.span {(q : ℤ)} := by
        ext k
        rw [LinearMap.mem_ker, Subtype.ext_iff, Ideal.mem_span_singleton]
        change k • x = 0 ↔ (q : ℤ) ∣ k
        rw [← hx_addOrd, addOrderOf_dvd_iff_zsmul_eq_zero]
      let eK : (ℤ ⧸ Ideal.span {(q : ℤ)}) ≃ₗ[ℤ] K :=
        (Submodule.quotEquivOfEq _ _ hφ_ker.symm).trans (LinearMap.quotKerEquivOfSurjective φ hφ_surj)
      have hcard_K : Nat.card K = q := by
        rw [← Nat.card_congr eK.toEquiv, Nat.card_congr (Int.quotientSpanNatEquivZMod q).toEquiv,
          Nat.card_zmod]
      have hlen_K : Module.length ℤ_[p] (ℤ_[p] ⊗[ℤ] K) = (q.factorization p : ℕ∞) := by
        let e1 : (ℤ_[p] ⊗[ℤ] (ℤ ⧸ Ideal.span {(q : ℤ)})) ≃ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ] K) :=
          TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℤ_[p] ℤ_[p]) eK
        let f_bi : ℤ_[p] →ₗ[ℤ] (ℤ ⧸ Ideal.span {(q : ℤ)}) →ₗ[ℤ] (ℤ_[p] ⧸ Ideal.span {(q : ℤ_[p])}) :=
          { toFun := fun a ↦
              Submodule.liftQ (Ideal.span {(q : ℤ)})
                { toFun := fun k ↦ Ideal.Quotient.mk (Ideal.span {(q : ℤ_[p])}) (a * (k : ℤ_[p]))
                  map_add' := fun k₁ k₂ ↦ by rw [Int.cast_add, mul_add, map_add]
                  map_smul' := fun r k ↦ by
                    change Ideal.Quotient.mk _ (a * ((r * k : ℤ) : ℤ_[p])) =
                      r • Ideal.Quotient.mk _ (a * (k : ℤ_[p]))
                    rw [Int.cast_mul, ← map_zsmul, zsmul_eq_mul]
                    congr 1; ring }
                (by
                  intro k hk
                  rw [LinearMap.mem_ker]
                  obtain ⟨m, rfl⟩ := Ideal.mem_span_singleton.1 hk
                  change Ideal.Quotient.mk (Ideal.span {(q : ℤ_[p])}) (a * (((q : ℤ) * m : ℤ) : ℤ_[p])) = 0
                  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
                  refine ⟨a * (m : ℤ_[p]), ?_⟩
                  push_cast; ring)
            map_add' := fun a₁ a₂ ↦ LinearMap.ext fun z ↦ by
              induction z using Submodule.Quotient.induction_on with
              | _ k =>
                change Ideal.Quotient.mk _ ((a₁ + a₂) * (k : ℤ_[p])) =
                  Ideal.Quotient.mk _ (a₁ * (k : ℤ_[p])) + Ideal.Quotient.mk _ (a₂ * (k : ℤ_[p]))
                rw [add_mul, map_add]
            map_smul' := fun r a ↦ LinearMap.ext fun z ↦ by
              induction z using Submodule.Quotient.induction_on with
              | _ k =>
                change Ideal.Quotient.mk _ (((r • a) : ℤ_[p]) * (k : ℤ_[p])) =
                  r • Ideal.Quotient.mk _ (a * (k : ℤ_[p]))
                rw [zsmul_eq_mul, ← map_zsmul, zsmul_eq_mul]
                congr 1; ring }
        let fwd : (ℤ_[p] ⊗[ℤ] (ℤ ⧸ Ideal.span {(q : ℤ)})) →ₗ[ℤ_[p]] (ℤ_[p] ⧸ Ideal.span {(q : ℤ_[p])}) :=
          { (TensorProduct.lift f_bi).toAddHom with
            map_smul' := fun r x ↦ by
              induction x using TensorProduct.inductionOn with
              | tmul a z =>
                induction z using Submodule.Quotient.induction_on with
                | _ k =>
                  change Ideal.Quotient.mk _ ((r * a) * (k : ℤ_[p])) =
                    r • Ideal.Quotient.mk _ (a * (k : ℤ_[p]))
                  change Ideal.Quotient.mk _ ((r * a) * (k : ℤ_[p])) =
                    Ideal.Quotient.mk _ r * Ideal.Quotient.mk _ (a * (k : ℤ_[p]))
                  rw [← map_mul, mul_assoc]
              | add x y hx hy =>
                change TensorProduct.lift f_bi (r • (x + y)) = r • TensorProduct.lift f_bi (x + y)
                rw [smul_add, map_add, map_add, smul_add]
                exact congrArg₂ (· + ·) hx hy }
        let bwd : (ℤ_[p] ⧸ Ideal.span {(q : ℤ_[p])}) →ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ] (ℤ ⧸ Ideal.span {(q : ℤ)})) :=
          Submodule.liftQ (Ideal.span {(q : ℤ_[p])})
            { toFun := fun a ↦ a ⊗ₜ[ℤ] (Ideal.Quotient.mk (Ideal.span {(q : ℤ)}) (1 : ℤ))
              map_add' := fun a₁ a₂ ↦ TensorProduct.add_tmul _ _ _
              map_smul' := fun r a ↦ rfl }
            (by
              intro a ha
              rw [LinearMap.mem_ker]
              obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
              change ((q : ℤ_[p]) * b) ⊗ₜ[ℤ] (Ideal.Quotient.mk (Ideal.span {(q : ℤ)}) (1 : ℤ)) = 0
              have hq_smul : ((q : ℤ_[p]) * b) = (q : ℤ) • b := by
                rw [zsmul_eq_mul, Int.cast_natCast]
              rw [hq_smul, TensorProduct.smul_tmul, ← map_zsmul]
              have h0 : Ideal.Quotient.mk (Ideal.span {(q : ℤ)}) ((q : ℤ) • (1 : ℤ)) = 0 := by
                rw [Ideal.Quotient.eq_zero_iff_mem, zsmul_eq_mul, mul_one]
                exact Ideal.subset_span rfl
              rw [h0, TensorProduct.tmul_zero])
        let e2 : (ℤ_[p] ⊗[ℤ] (ℤ ⧸ Ideal.span {(q : ℤ)})) ≃ₗ[ℤ_[p]] (ℤ_[p] ⧸ Ideal.span {(q : ℤ_[p])}) :=
          LinearEquiv.ofLinearMap fwd bwd
            (LinearMap.ext fun z ↦ by
              induction z using Submodule.Quotient.induction_on with
              | _ a =>
                change Ideal.Quotient.mk _ (a * (1 : ℤ_[p])) = Ideal.Quotient.mk _ a
                rw [mul_one])
            (LinearMap.ext fun t ↦ by
              induction t using TensorProduct.inductionOn with
              | tmul a z =>
                induction z using Submodule.Quotient.induction_on with
                | _ k =>
                  change (a * (k : ℤ_[p])) ⊗ₜ[ℤ] Ideal.Quotient.mk (Ideal.span {(q : ℤ)}) (1 : ℤ) =
                    a ⊗ₜ[ℤ] Ideal.Quotient.mk (Ideal.span {(q : ℤ)}) k
                  have hk : a * (k : ℤ_[p]) = k • a := by rw [zsmul_eq_mul, mul_comm]
                  rw [hk, TensorProduct.smul_tmul, ← map_zsmul, zsmul_eq_mul, mul_one, Int.cast_id]
              | add x y hx hy =>
                rw [map_add, map_add, hx, hy])
        let _ : New.DVR ℤ_[p] := {}
        rw [← e1.length_eq, e2.length_eq,
          New.length_quotient_span_singleton_eq_addVal_norm (O := ℤ_[p]) (R := ℤ_[p]),
          Algebra.norm_self]
        by_cases hqp : q = p
        · subst hqp
          rw [hp.factorization_self, Nat.cast_one]
          exact IsDiscreteValuationRing.addVal_uniformizer PadicInt.irreducible_p
        · have hnotdvd : ¬ p ∣ q := fun hdvd ↦ hqp ((Nat.prime_dvd_prime_iff_eq hp hq_prime).1 hdvd).symm
          have hfac0 : q.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnotdvd
          rw [hfac0, Nat.cast_zero]
          have hu : IsUnit (q : ℤ_[p]) := by
            rw [PadicInt.isUnit_iff]
            have hne : (q : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hq_prime.ne_zero
            change ‖(q : ℚ_[p])‖ = 1
            rw [Padic.norm_eq_zpow_neg_valuation hne]
            have hv0 : padicValRat p (q : ℚ) = 0 := by
              rw [padicValRat.of_nat, ← Nat.factorization_def q hp]
              exact Nat.cast_eq_zero.2 hfac0
            have hval : (q : ℚ_[p]).valuation = 0 := by
              change Padic.valuation ((q : ℚ) : ℚ_[p]) = 0
              rw [Padic.valuation_ratCast]
              exact hv0
            rw [hval, neg_zero, zpow_zero]
          exact IsDiscreteValuationRing.addVal_eq_zero_iff.2 hu
      have _ : Finite (M ⧸ K) := Finite.of_surjective _ K.mkQ_surjective
      have hcard_mul : Nat.card M = Nat.card K * Nat.card (M ⧸ K) := K.card_eq_card_quotient_mul_card
      rw [hcard, hcard_K] at hcard_mul
      have hquot_lt : Nat.card (M ⧸ K) < n := by
        have hq_gt : 1 < q := hq_prime.one_lt
        have hmq_pos : 0 < Nat.card (M ⧸ K) := Nat.card_pos
        nlinarith
      have hlen_quot : Module.length ℤ_[p] (ℤ_[p] ⊗[ℤ] (M ⧸ K)) =
          ((Nat.card (M ⧸ K)).factorization p : ℕ∞) :=
        ih (Nat.card (M ⧸ K)) hquot_lt (M ⧸ K) rfl
      have hinj : Function.Injective (K.subtype.lTensor ℤ_[p]) :=
        Module.Flat.lTensor_preserves_injective_linearMap K.subtype K.injective_subtype
      have hsurj : Function.Surjective (K.mkQ.lTensor ℤ_[p]) :=
        LinearMap.lTensor_surjective ℤ_[p] K.mkQ_surjective
      have hexact : Function.Exact (K.subtype.lTensor ℤ_[p]) (K.mkQ.lTensor ℤ_[p]) :=
        lTensor_exact ℤ_[p] (LinearMap.exact_subtype_mkQ K) K.mkQ_surjective
      have hadd := Module.length_eq_add_of_exact
        (K.subtype.baseChange ℤ_[p]) (K.mkQ.baseChange ℤ_[p]) hinj hsurj hexact
      rw [hadd, hlen_K, hlen_quot, hcard_mul,
        Nat.factorization_mul hq_prime.ne_zero (Nat.card_pos.ne'), Finsupp.add_apply, Nat.cast_add]

/-- **Exact cardinality of `ℤ_[p] ⊗[ℤ] Q` for any finite abelian group `Q`:**
`Nat.card (ℤ_[p] ⊗[ℤ] Q) = p ^ (Nat.card Q).factorization p`. -/
theorem card_padicInt_tensor_finite_eq_pow_factorization (p : ℕ) [Fact p.Prime]
    (Q : Type) [AddCommGroup Q] [Finite Q] :
    Nat.card (ℤ_[p] ⊗[ℤ] Q) = p ^ (Nat.card Q).factorization p := by
  have hlen := length_padicInt_tensor_finite_eq_factorization p Q
  have hlt : Module.length ℤ_[p] (ℤ_[p] ⊗[ℤ] Q) < ⊤ := by rw [hlen]; exact WithTop.coe_lt_top _
  rw [New.card_eq_pow_length hlt, natCard_residueField_padicInt p]
  congr 1
  revert hlt
  rw [hlen]
  intro _
  rfl

end PadicTensorFinite

/-! ### 2. Actual consumer caller of `CMRayRegulator.cm_cone_card_of_smoothed_class_formula` -/

section CMRayCaller

private def setOfEq {α : Type*} {s t : Set α} (h : s = t) : s ≃ t where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma exists_finPlace_above_cm {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (v : New.FinPlace K) :
    ∃ w : New.FinPlace L, w.below K = v := by
  obtain ⟨P, _, hP_prime, hP_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral v.asIdeal (⊥ : Ideal (𝓞 L))
      (by simp [Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))])
  have hP_ne : P ≠ ⊥ := by
    intro hbot
    have h0 : v.asIdeal = ⊥ := by
      rw [← hP_under, hbot]
      exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))
    exact v.ne_bot h0
  exact ⟨⟨P, hP_prime, hP_ne⟩, HeightOneSpectrum.ext hP_under⟩

private lemma below_below_cm {K M L : Type} [Field K] [NumberField K]
    [Field M] [NumberField M] [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    (u : New.FinPlace L) : (u.below M).below K = u.below K := by
  apply HeightOneSpectrum.ext
  change Ideal.comap (algebraMap (𝓞 K) (𝓞 M)) (Ideal.comap (algebraMap (𝓞 M) (𝓞 L)) u.asIdeal) =
    Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) u.asIdeal
  rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]

private lemma finite_places_above_finset_cm {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (B : Finset (New.FinPlace K)) :
    ({u : New.FinPlace L | u.below K ∈ B} : Set (New.FinPlace L)).Finite := by
  have hEq : ({u : New.FinPlace L | u.below K ∈ B} : Set (New.FinPlace L)) =
      ⋃ v ∈ (B : Set (New.FinPlace K)), {u : New.FinPlace L | u.below K = v} := by
    ext u; simp
  rw [hEq]
  refine B.finite_toSet.biUnion fun v _ ↦ ?_
  obtain ⟨w₀, hw₀⟩ := exists_finPlace_above_cm (L := L) v
  have hefg := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := K) (L := L) (w := w₀)
  rw [hw₀] at hefg
  refine Set.finite_of_ncard_ne_zero fun h0 ↦ ?_
  rw [h0, zero_mul] at hefg
  exact Module.finrank_pos.ne hefg

private lemma cmray_placeLog_eq {L : Type} [Field L] [NumberField L]
    {S₁ S₂ : Set (New.FinPlace L)} (hS : S₁ = S₂)
    (i₁ : S₁ ⊕ NumberField.InfinitePlace L) (i₂ : S₂ ⊕ NumberField.InfinitePlace L)
    (hi : (Equiv.sumCongr (setOfEq hS) (Equiv.refl _)) i₁ = i₂)
    (x₁ x₂ : Lˣ) (hx : x₁ = x₂) :
    CMRay.placeLog i₁ x₁ = placeLog L i₂ x₂ := by
  subst hS hx
  cases i₁ with
  | inl w =>
    have h2 : i₂ = Sum.inl w := hi.symm
    subst h2; rfl
  | inr w =>
    have h2 : i₂ = Sum.inr w := hi.symm
    subst h2; rfl

/-- **ACTUAL CONSUMER CALLER of `CMRayRegulator.cm_cone_card_of_smoothed_class_formula` (DKSW
Lemmas 2.12–2.13, ALL primes including wildly ramified `v ∣ 2`):**
for EVERY finite abelian CM extension `H / F` (`U, c, U_plus`), EVERY Galois-stable finite set
`B : Finset (FinPlace H)` (`Bfix := cmFixedPlaces F B`, `Sc := Bfix.image (FinPlace.below F)`),
EVERY finite set `T_F` of unramified primes of `F` disjoint from `B` with torsion-free
`smoothUnits H T_H`, and ANY compatible cocycles `(z, p, h)`, discharges `x`, `hreg`, and `hformula`
of `CMRayRegulator.cm_cone_card_of_smoothed_class_formula` unconditionally to give:
`Nat.card (M ⧸ normImage (cmConjugation F H) M) =`
`  ‖∏_{ψ odd} ((∏_{v ∈ T_F} (1 - ψ(v) * N v)) * (∏_{v ∈ Sc} (1 - ψ(v))) * L_F(0, ψ))‖`. -/
theorem cm_cone_card_eq_smoothed_depleted_L_zero
    {F H : Type} [Field F] [New.EmbeddedNumberField F] [IsTotallyReal F]
    [Field H] [New.EmbeddedNumberField H] [IsCMField H]
    [Algebra F H] [IsScalarTower F H New.Ω] [IsGalois F H]
    [Algebra F (maximalRealSubfield H)] [IsScalarTower F (maximalRealSubfield H) H]
    [IsScalarTower F (maximalRealSubfield H) New.Ω] [IsGalois F (maximalRealSubfield H)]
    (U : OpenSubgroup Gal(New.Ω / F)) [U.toSubgroup.Normal] [New.IsProGalois U.toSubgroup H New.Ω]
    [IsMulCommutative (Gal(New.Ω / F) ⧸ U.toSubgroup)]
    {c : Gal(New.Ω / F) ⧸ U.toSubgroup} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (U_plus : OpenSubgroup Gal(New.Ω / F)) [U_plus.toSubgroup.Normal]
    [New.IsProGalois U_plus.toSubgroup (maximalRealSubfield H) New.Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    (B : Finset (New.FinPlace H)) (hB : ∀ (g : H ≃ₐ[F] H) w, w ∈ B → g • w ∈ B)
    (w₀ : NumberField.InfinitePlace H)
    (T_F : Finset (New.FinPlace F))
    (hT_unr : ∀ v ∈ T_F, New.inertiaGroup Gal(New.Ω / F) (New.placeOver v) ≤ U.toSubgroup)
    (hDisjB : Disjoint (↑B : Set (New.FinPlace H)) {w : New.FinPlace H | w.below F ∈ T_F})
    (hsmooth : ∀ ζ : Hˣ, IsOfFinOrder ζ →
      ζ ∈ New.smoothUnits H {w : New.FinPlace H | w.below F ∈ T_F} → ζ = 1)
    (z : New.Z2 (galoisClassRep F H))
    (p : ∀ j, New.Z2 (orbitLocalRep (F := F) (cmFixedPlaces F B) (Finset.univ : Finset (InfinitePlace H))
      (Sum.inr (Subtype.mk w₀ (Finset.mem_univ _))) j))
    (h : ∀ j, CompatibleClasses (p j) z
      (subgroupIncl (orbitDecomposition (F := F) (cmFixedPlaces F B)
        (Finset.univ : Finset (InfinitePlace H)) (Sum.inr (Subtype.mk w₀ (Finset.mem_univ _))) j))
      (orbitEmbedding (F := F) (cmFixedPlaces F B)
        (Finset.univ : Finset (InfinitePlace H)) (Sum.inr (Subtype.mk w₀ (Finset.mem_univ _))) j)) :
    let Bfix := cmFixedPlaces F B
    let T_H : Set (New.FinPlace H) := {w : New.FinPlace H | w.below F ∈ T_F}
    let hT_stable : ∀ (g : H ≃ₐ[F] H) w, w ∈ T_H → g • w ∈ T_H := fun g w hw ↦ by
      change (g • w).below F ∈ T_F
      have heq : (g • w).below F = w.below F := by
        apply HeightOneSpectrum.ext
        ext a
        change algebraMap (𝓞 F) (𝓞 H) a ∈ (g • w).asIdeal ↔ algebraMap (𝓞 F) (𝓞 H) a ∈ w.asIdeal
        have hc' := GroundTheory.Global.AdeleBaseChange.comapPrime_eq_inv_smul g⁻¹ w
        rw [inv_inv] at hc'
        rw [← hc']
        change (RingOfIntegers.mapRingHom g⁻¹.toRingHom) (algebraMap (𝓞 F) (𝓞 H) a) ∈ w.asIdeal ↔ _
        have hfix : RingOfIntegers.mapRingHom g⁻¹.toRingHom (algebraMap (𝓞 F) (𝓞 H) a) =
            algebraMap (𝓞 F) (𝓞 H) a :=
          Subtype.ext (g⁻¹.commutes (a : F))
        rw [hfix]
      rwa [heq]
    let u := cmFixedResidualCoefficient B hB T_H hT_stable
    let M := AssembledModule z
      (orbitDecomposition (F := F) Bfix (Finset.univ : Finset (InfinitePlace H))
        (Sum.inr (Subtype.mk w₀ (Finset.mem_univ _))))
      p
      (orbitEmbedding (F := F) Bfix (Finset.univ : Finset (InfinitePlace H))
        (Sum.inr (Subtype.mk w₀ (Finset.mem_univ _))))
      h u
    let Sc : Finset (New.FinPlace F) := Bfix.image (New.FinPlace.below F)
    let _ : Finite (Gal(New.Ω / F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
    ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
        ((∏ v ∈ T_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
          (∏ v ∈ Sc, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ =
      (Nat.card (M ⧸ normImage (cmConjugation F H) M) : ℝ) := by
  intro Bfix T_H hT_stable u M Sc hFinG hFintypeHom
  let Hplus := maximalRealSubfield H
  let belowHp := New.FinPlace.below Hplus (L := H)
  let S_H : Set (New.FinPlace H) := {w : New.FinPlace H | w.below F ∈ Sc}
  have hGal_comm : ∀ g₁ g₂ : H ≃ₐ[F] H, g₁ * g₂ = g₂ * g₁ := by
    let res : Gal(New.Ω / F) →* (H ≃ₐ[F] H) := AlgEquiv.restrictNormalHom H
    have hsurj : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective New.Ω
    have hker : U.toSubgroup ≤ res.ker := by
      intro σ hσ
      rw [MonoidHom.mem_ker]
      apply AlgEquiv.ext
      intro x
      apply FaithfulSMul.algebraMap_injective H New.Ω
      exact (σ.restrictNormal_commutes H x).trans
        (smul_algebraMap (⟨σ, hσ⟩ : U.toSubgroup) x)
    let q : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* (H ≃ₐ[F] H) := QuotientGroup.lift U.toSubgroup res hker
    have hq_surj : Function.Surjective q := fun g ↦ by
      obtain ⟨σ, rfl⟩ := hsurj g; exact ⟨QuotientGroup.mk σ, rfl⟩
    intro g₁ g₂
    obtain ⟨x₁, rfl⟩ := hq_surj g₁
    obtain ⟨x₂, rfl⟩ := hq_surj g₂
    rw [← map_mul, ← map_mul, IsMulCommutative.is_comm.comm]
  have hBfix_eq : (↑Bfix : Set (New.FinPlace H)) = S_H := by
    ext w
    simp only [Finset.mem_coe, Bfix, S_H, Set.mem_ofPred_eq, Sc, Finset.mem_image]
    constructor
    · intro hw
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w', hw', hbelow⟩
      have hw'_B : w' ∈ B := (Finset.mem_filter.1 hw').1
      have hw'_fix : cmConjugation F H • w' = w' := (Finset.mem_filter.1 hw').2
      obtain ⟨g, hg⟩ := New.FinPlace.exists_gal_comap_eq hbelow
      have hg_smul : g⁻¹ • w' = w := by
        rw [← GroundTheory.Global.AdeleBaseChange.comapPrime_eq_inv_smul]
        exact hg
      refine Finset.mem_filter.2 ⟨hg_smul ▸ hB g⁻¹ w' hw'_B, ?_⟩
      rw [← hg_smul, ← mul_smul, hGal_comm (cmConjugation F H) g⁻¹, mul_smul, hw'_fix]
  have hSc_c : ∀ v ∈ Sc,
      c ∈ (New.decompGroup Gal(New.Ω / F) (New.placeOver v)).map (QuotientGroup.mk' U.toSubgroup) := by
    intro v hv
    obtain ⟨g_c, hg_c⟩ := QuotientGroup.mk_surjective c
    have hg_c_Uplus : g_c ∈ U_plus.toSubgroup := by
      rw [hU_plus]; change QuotientGroup.mk' U.toSubgroup g_c ∈ Subgroup.zpowers c
      rw [QuotientGroup.mk'_apply, hg_c]; exact Subgroup.mem_zpowers c
    have hg_c_notU : g_c ∉ U.toSubgroup := fun hU ↦
      hc1 (hg_c.symm.trans ((QuotientGroup.eq_one_iff g_c).2 hU))
    have hres_gc : AlgEquiv.restrictNormalHom H g_c = cmConjugation F H := by
      let σ : H ≃ₐ[F] H := AlgEquiv.restrictNormalHom H g_c
      have hfix_Hp : ∀ y : Hplus, σ (algebraMap Hplus H y) = algebraMap Hplus H y := fun y ↦ by
        apply FaithfulSMul.algebraMap_injective H New.Ω
        exact (g_c.restrictNormal_commutes H (algebraMap Hplus H y)).trans
          (by
            rw [← IsScalarTower.algebraMap_apply Hplus H New.Ω]
            exact smul_algebraMap (⟨g_c, hg_c_Uplus⟩ : U_plus.toSubgroup) y)
      have hne_one : σ ≠ 1 := by
        intro h1
        have hfix_H : ∀ x : H, g_c • algebraMap H New.Ω x = algebraMap H New.Ω x := fun x ↦ by
          have := congrArg (algebraMap H New.Ω) (congrArg (fun f : H ≃ₐ[F] H ↦ f x) h1)
          exact (g_c.restrictNormal_commutes H x).symm.trans this
        have hU_fix := (New.eq_fixingSubgroup_of_isProGalois (K := F) (L := H) (V := U.toSubgroup)).1
        exact hg_c_notU (hU_fix.symm ▸ fun ⟨_, x, hx⟩ ↦ hx ▸ hfix_H x)
      let σ_Hp : H ≃ₐ[Hplus] H := { σ.toRingEquiv with commutes' := hfix_Hp }
      have hσ_cases : σ_Hp = 1 ∨ σ_Hp = IsCMField.complexConj H := by
        induction σ_Hp using New.Cohomology.gal_maximalReal_induction with
        | h_one => exact Or.inl rfl
        | h_conj => exact Or.inr rfl
      rcases hσ_cases with h1 | hconj
      · have hσ1 : σ = 1 := AlgEquiv.ext fun x ↦ congrArg (fun f : H ≃ₐ[Hplus] H ↦ f x) h1
        exact absurd hσ1 hne_one
      · exact AlgEquiv.ext fun x ↦ congrArg (fun f : H ≃ₐ[Hplus] H ↦ f x) hconj
    obtain ⟨w_v, hw_v, hw_v_below⟩ := v.isPlaceOver_placeOver.exists_above (L := H)
    have hw_v_Bfix : w_v ∈ Bfix := by
      have : w_v ∈ S_H := show w_v.below F ∈ Sc from hw_v_below.symm ▸ hv
      rwa [← hBfix_eq, Finset.mem_coe] at this
    have hw_v_fix : cmConjugation F H • w_v = w_v := (Finset.mem_filter.1 hw_v_Bfix).2
    have hmove : New.IsPlaceOver (g_c • New.placeOver v) w_v := by
      intro x
      let g := AlgEquiv.restrictNormalHom H g_c
      let y := RingOfIntegers.mapRingHom (g⁻¹ : H ≃ₐ[F] H).toRingHom x
      have hy : g_c • algebraMap H New.Ω (y : H) = algebraMap H New.Ω (x : H) := by
        change g_c (algebraMap H New.Ω (y : H)) = _
        rw [← g_c.restrictNormal_commutes H]
        exact congrArg (algebraMap H New.Ω) (g.apply_symm_apply (x : H))
      have hyw : y ∈ w_v.asIdeal ↔ x ∈ w_v.asIdeal := by
        change x ∈ (GroundTheory.Global.AdeleBaseChange.comapPrime (g⁻¹ : H ≃ₐ[F] H).toRingEquiv w_v).asIdeal ↔ _
        rw [GroundTheory.Global.AdeleBaseChange.comapPrime_eq_inv_smul, inv_inv]
        change x ∈ (AlgEquiv.restrictNormalHom H g_c • w_v).asIdeal ↔ _
        rw [hres_gc, hw_v_fix]
      rw [← hy]
      exact (New.smul_apply_smul_lt_one_iff g_c).trans ((hw_v y).trans hyw)
    obtain ⟨u_el, hu_el⟩ := hmove.exists_smul U.toSubgroup hw_v
    refine ⟨u_el.1 * g_c, MulAction.mem_stabilizer_iff.2 (by rw [mul_smul]; exact hu_el), ?_⟩
    rw [map_mul, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff u_el.1).2 u_el.2, one_mul]
    exact hg_c
  have hDisj_Sc : Disjoint Sc T_F := by
    rw [Finset.disjoint_left]
    intro v hvSc hvTF
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hvSc
    have hwB : w ∈ (↑B : Set (New.FinPlace H)) := (Finset.mem_filter.1 hw).1
    exact Set.disjoint_left.1 hDisjB hwB hvTF
  have htf : ∀ ζ : Hˣ, IsOfFinOrder ζ → ζ ∈ raySUnits H S_H T_H → ζ = 1 := fun ζ hfin hmem ↦
    hsmooth ζ hfin fun w hw ↦ by
      have h1 := hmem.1 w hw
      rwa [← New.v_algebraMap_eq_valuation (w := w), map_sub, map_one]
  obtain ⟨⟨b_plus⟩, -, hmain, -⟩ :=
    cm_smoothed_depleted_regulator_and_card_formula U hc2 hc1 U_plus hU_plus Sc T_F hDisj_Sc hT_unr
      hSc_c htf w₀
  have hSHp_eq : ({wp : New.FinPlace Hplus | wp.below F ∈ Sc} : Set (New.FinPlace Hplus)) =
      belowHp '' (↑Bfix : Set (New.FinPlace H)) := by
    rw [hBfix_eq]
    ext wp
    constructor
    · intro hwp
      obtain ⟨w, hw⟩ := exists_finPlace_above_cm (L := H) wp
      refine ⟨w, ?_, hw⟩
      change w.below F ∈ Sc
      rw [← below_below_cm (M := Hplus), hw]
      exact hwp
    · rintro ⟨w, hw, rfl⟩
      change (w.below Hplus).below F ∈ Sc
      rw [below_below_cm]; exact hw
  have hTHp_eq : ({wp : New.FinPlace Hplus | wp.below F ∈ T_F} : Set (New.FinPlace Hplus)) =
      belowHp '' T_H := by
    ext wp
    constructor
    · intro hwp
      obtain ⟨w, hw⟩ := exists_finPlace_above_cm (L := H) wp
      refine ⟨w, ?_, hw⟩
      change w.below F ∈ T_F
      rw [← below_below_cm (M := Hplus), hw]
      exact hwp
    · rintro ⟨w, hw, rfl⟩
      change (w.below Hplus).below F ∈ T_F
      rw [below_below_cm]; exact hw
  let U_set : Set (New.FinPlace H) := (↑Bfix : Set (New.FinPlace H))
  let rows := {i : U_set ⊕ NumberField.InfinitePlace H // i ≠ Sum.inr w₀}
  let v₀ : NumberField.InfinitePlace Hplus := cmInfinitePlaceEquiv H w₀
  let realRows := CMRay.realRowEquiv (fun w (hw : w ∈ U_set) ↦ (Finset.mem_filter.1 hw).2)
  let _ : Fintype S_H := (finite_places_above_finset_cm (K := F) (L := H) Sc).fintype
  let _ : Fintype ({wp : New.FinPlace Hplus | wp.below F ∈ Sc} : Set (New.FinPlace Hplus)) :=
    (finite_places_above_finset_cm (K := F) (L := Hplus) Sc).fintype
  let eU : U_set ≃ S_H := setOfEq hBfix_eq
  let eHp : (belowHp '' U_set) ≃ ({wp : New.FinPlace Hplus | wp.below F ∈ Sc} : Set (New.FinPlace Hplus)) :=
    setOfEq hSHp_eq.symm
  let eRowsHp : rows ≃
      {i : ({wp : New.FinPlace Hplus | wp.below F ∈ Sc} : Set (New.FinPlace Hplus)) ⊕
        NumberField.InfinitePlace Hplus // i ≠ Sum.inr v₀} :=
    { toFun := fun i ↦
        ⟨(Equiv.sumCongr eHp (Equiv.refl _)) (realRows i.1), fun h ↦ by
          have h1 := congrArg (Equiv.sumCongr eHp (Equiv.refl _)).symm h
          rw [Equiv.symm_apply_apply] at h1
          exact i.2 (realRows.injective h1)⟩
      invFun := fun i ↦
        ⟨realRows.symm ((Equiv.sumCongr eHp.symm (Equiv.refl _)) i.1), fun h ↦ by
          have h1 := congrArg realRows h
          rw [Equiv.apply_symm_apply] at h1
          exact i.2 ((Equiv.sumCongr eHp.symm (Equiv.refl _)).injective h1)⟩
      left_inv := fun i ↦ Subtype.ext (by simp)
      right_inv := fun i ↦ Subtype.ext (by simp) }
  let eRowsH : rows ≃ {i : S_H ⊕ NumberField.InfinitePlace H // i ≠ Sum.inr w₀} :=
    { toFun := fun i ↦
        ⟨(Equiv.sumCongr eU (Equiv.refl _)) i.1, fun h ↦ i.2 (by
          have h1 := congrArg (Equiv.sumCongr eU.symm (Equiv.refl _)) h
          simpa using h1)⟩
      invFun := fun i ↦
        ⟨(Equiv.sumCongr eU.symm (Equiv.refl _)) i.1, fun h ↦ i.2 (by
          have h1 := congrArg (Equiv.sumCongr eU (Equiv.refl _)) h
          simpa using h1)⟩
      left_inv := fun i ↦ Subtype.ext (by simp)
      right_inv := fun i ↦ Subtype.ext (by simp) }
  let eUnits_Hp : raySUnits Hplus {wp : New.FinPlace Hplus | wp.below F ∈ Sc}
      {wp : New.FinPlace Hplus | wp.below F ∈ T_F} ≃* raySUnits Hplus (belowHp '' U_set) (belowHp '' T_H) :=
    MulEquiv.subgroupCongr (by rw [hSHp_eq, hTHp_eq])
  let x : rows → CMRay.raySUnits Hplus (belowHp '' U_set) (belowHp '' T_H) :=
    fun j ↦ eUnits_Hp (b_plus (eRowsHp j)).toMul
  let unitsEquiv := CMRay.raySUnitEquiv (cmFixedPlaces_stable B hB) hT_stable
    (fun w (hw : w ∈ U_set) ↦ (Finset.mem_filter.1 hw).2) hsmooth
  let eUnits_H : CMRay.raySUnits H U_set T_H ≃* raySUnits H S_H T_H :=
    MulEquiv.subgroupCongr (by change raySUnits H (↑Bfix) T_H = raySUnits H S_H T_H; rw [hBfix_eq])
  let eUnits_tot : Additive (raySUnits Hplus {wp : New.FinPlace Hplus | wp.below F ∈ Sc}
        {wp : New.FinPlace Hplus | wp.below F ∈ T_F}) ≃ₗ[ℤ] Additive (raySUnits H S_H T_H) :=
    (eUnits_Hp.trans (unitsEquiv.trans eUnits_H)).toAdditive.toIntLinearEquiv
  let b_H : Module.Basis {i : S_H ⊕ NumberField.InfinitePlace H // i ≠ Sum.inr w₀} ℤ
      (Additive (raySUnits H S_H T_H)) :=
    ((b_plus.reindex eRowsHp.symm).map eUnits_tot).reindex eRowsH
  have hminor_Hp : CMRay.logMinor (fun i : rows ↦ realRows i.1) (fun j ↦ (x j).1) =
      logMinor Hplus Subtype.val (fun j ↦ (b_plus j).toMul.1) := by
    unfold CMRay.logMinor logMinor
    rw [← Matrix.det_reindex_self eRowsHp]
    congr 1
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    refine cmray_placeLog_eq hSHp_eq.symm _ _ ?_ _ _ ?_
    · change (Equiv.sumCongr eHp (Equiv.refl _)) (realRows (eRowsHp.symm i).1) = i.1
      exact congrArg Subtype.val (eRowsHp.apply_symm_apply i)
    · change (eUnits_Hp (b_plus (eRowsHp (eRowsHp.symm j))).toMul).1 = (b_plus j).toMul.1
      rw [eRowsHp.apply_symm_apply]
      rfl
  have hminor_H : CMRay.logMinor (fun i : rows ↦ i.1) (fun j ↦ (unitsEquiv (x j)).1) =
      logMinor H Subtype.val (fun j ↦ (b_H j).toMul.1) := by
    unfold CMRay.logMinor logMinor
    rw [← Matrix.det_reindex_self eRowsH]
    congr 1
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    refine cmray_placeLog_eq hBfix_eq _ _ ?_ _ _ ?_
    · exact congrArg Subtype.val (eRowsH.apply_symm_apply i)
    · have hb : b_H j = eUnits_tot (b_plus (eRowsHp (eRowsH.symm j))) := by
        simp only [b_H, Basis.reindex_apply, Basis.map_apply, Equiv.symm_symm]
      rw [hb]
      rfl
  obtain ⟨hreg_Hp, hform_Hp⟩ := hmain b_plus b_H
  have hcard_Hp_eq : Nat.card (New.IdeleRayClassGroup Hplus
        {wp : New.FinPlace Hplus | wp.below F ∈ Sc} {wp : New.FinPlace Hplus | wp.below F ∈ T_F}) =
      Nat.card (New.IdeleRayClassGroup Hplus (belowHp '' U_set) (belowHp '' T_H)) := by
    rw [hSHp_eq, hTHp_eq]
  have hcard_H_eq : Nat.card (New.IdeleRayClassGroup H S_H T_H) =
      Nat.card (New.IdeleRayClassGroup H U_set T_H) := by
    change Nat.card (New.IdeleRayClassGroup H S_H T_H) = Nat.card (New.IdeleRayClassGroup H (↑Bfix) T_H)
    rw [hBfix_eq]
  have hreg' : CMRay.logMinor (fun i : rows ↦ realRows i.1) (fun j ↦ (x j).1) ≠ 0 := by
    rwa [hminor_Hp]
  have hformula' :
      ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ((∏ v ∈ T_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
            (∏ v ∈ Sc, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ *
        ((Nat.card (New.IdeleRayClassGroup Hplus (belowHp '' U_set) (belowHp '' T_H)) : ℝ) *
          |CMRay.logMinor (fun i : rows ↦ realRows i.1) (fun j ↦ (x j).1)|) =
      (Nat.card (New.IdeleRayClassGroup H U_set T_H) : ℝ) *
        |CMRay.logMinor (fun i : rows ↦ i.1) (fun j ↦ (unitsEquiv (x j)).1)| := by
    rw [hminor_Hp, hminor_H, ← hcard_Hp_eq, ← hcard_H_eq]
    exact hform_Hp
  exact CMRay.cm_cone_card_of_smoothed_class_formula B hB w₀ T_H hT_stable hsmooth hDisjB
    (finite_places_above_finset_cm (K := F) (L := H) T_F) z p h x _ hreg' hformula'

end CMRayCaller

/-! ### 3. Actual dyadic cyclotomic-layer H5 caller (`DyadicLayerIndex` + `RitterWeissMinusCoefficients`) -/

section DyadicLayerAnalyticHelper

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
local instance dyadicConeAnalyticThePrime2 : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
local notation "base" => maximalRealSubfield E

/-- Helper isolating the global `AbelianClassNumberMinus` algebra instance on `layerField 2 E b`
from `RitterWeissLayer.layerBaseAlgebra b` (avoiding any `Algebra base H` diamond). -/
private theorem dyadic_layer_ana_formula (b : ℕ)
    (Sc : Finset (New.FinPlace base)) (prime : New.FinPlace base)
    (hDisj : Disjoint Sc {prime})
    (hT_unr : ∀ v ∈ ({prime} : Finset (New.FinPlace base)),
      New.inertiaGroup Gal(New.Ω / base) (New.placeOver v) ≤ (layerPlusSubgroup 2 E b).toSubgroup)
    (hSc_c : ∀ v ∈ Sc, layerPlusConj 2 E b ∈
      (New.decompGroup Gal(New.Ω / base) (New.placeOver v)).map
        (QuotientGroup.mk' (layerPlusSubgroup 2 E b).toSubgroup))
    (htf : ∀ ζ : (New.OddPart.layerField 2 E b)ˣ, IsOfFinOrder ζ →
      ζ ∈ raySUnits (New.OddPart.layerField 2 E b)
        {w : New.FinPlace (New.OddPart.layerField 2 E b) | w.below base ∈ Sc}
        {w : New.FinPlace (New.OddPart.layerField 2 E b) | w.below base ∈ ({prime} : Finset (New.FinPlace base))} →
      ζ = 1) :
    let H := New.OddPart.layerField 2 E b
    let Hplus := maximalRealSubfield H
    let S_H : Set (New.FinPlace H) := {w : New.FinPlace H | w.below base ∈ Sc}
    let T_H : Set (New.FinPlace H) := {w : New.FinPlace H | w.below base ∈ ({prime} : Finset (New.FinPlace base))}
    let S_Hp : Set (New.FinPlace Hplus) := {w : New.FinPlace Hplus | w.below base ∈ Sc}
    let T_Hp : Set (New.FinPlace Hplus) := {w : New.FinPlace Hplus | w.below base ∈ ({prime} : Finset (New.FinPlace base))}
    let U := layerPlusSubgroup 2 E b
    let cU := layerPlusConj 2 E b
    let _ : Finite (Gal(New.Ω / base) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
    ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ cU ≠ 1),
        ((1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) prime.asIdeal * (prime.q : ℂ)) *
          (∏ v ∈ Sc, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ *
      (Nat.card (New.IdeleRayClassGroup Hplus S_Hp T_Hp) : ℝ) =
    (Nat.card (New.IdeleRayClassGroup H S_H T_H) : ℝ) *
      (2 : ℝ) ^ (S_H.ncard + Fintype.card (NumberField.InfinitePlace H) - 1) := by
  intro H Hplus S_H T_H S_Hp T_Hp U cU hFinG hFintypeHom
  obtain ⟨-, -, -, hana⟩ :=
    cm_smoothed_depleted_regulator_and_card_formula (F := base) (H := H)
      U (layerPlusConj_mul_self (ℓ := 2) (E := E) b) (layerPlusConj_ne_one (ℓ := 2) (E := E) b)
      (layerPlusMaxRealSubgroup 2 E b) rfl Sc {prime} hDisj hT_unr hSc_c htf
      (layerRealPlace (ℓ := 2) (E := E) b)
  simp only [Finset.prod_singleton] at hana
  convert hana using 3
  congr 1
  congr 1
  let _ : Fintype S_H := (finite_places_above_finset_cm (K := base) (L := H) Sc).fintype
  exact (Nat.card_coe_set_eq S_H).symm.trans Nat.card_eq_fintype_card

/-- Helper: on `H = layerField 2 E b`, using the global `Algebra base H` instance (matching
`AbelianClassNumberMinus`), the places of `H` fixed by `star` among `placesDividing H 2` are
precisely `{w | w.below base ∈ Sc}` where `Sc` is their image in `FinPlace base`, and every
`v ∈ Sc` satisfies `layerPlusConj 2 E b ∈ D_v`. -/
private lemma dyadic_layer_fixed_places_global (b : ℕ) :
    let H := New.OddPart.layerField 2 E b
    let Bfix : Finset (New.FinPlace H) :=
      (New.finite_natCast_mem (K := H) 2).toFinset.filter fun w ↦ cmConjugation base H • w = w
    let U := layerPlusSubgroup 2 E b
    let cU := layerPlusConj 2 E b
    let Sc : Finset (New.FinPlace base) := Bfix.image (New.FinPlace.below base)
    (↑Bfix : Set (New.FinPlace H)) = {w : New.FinPlace H | w.below base ∈ Sc} ∧
    ∀ v ∈ Sc, cU ∈ (New.decompGroup Gal(New.Ω / base) (New.placeOver v)).map (QuotientGroup.mk' U.toSubgroup) := by
  intro H Bfix U cU Sc
  have hGal_comm : ∀ g₁ g₂ : H ≃ₐ[base] H, g₁ * g₂ = g₂ * g₁ := by
    let res : Gal(New.Ω / base) →* (H ≃ₐ[base] H) := AlgEquiv.restrictNormalHom H
    have hsurj : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective New.Ω
    have hker : U.toSubgroup ≤ res.ker := by
      intro σ hσ
      rw [MonoidHom.mem_ker]
      apply AlgEquiv.ext; intro x
      apply FaithfulSMul.algebraMap_injective H New.Ω
      exact (σ.restrictNormal_commutes H x).trans (smul_algebraMap (⟨σ, hσ⟩ : U.toSubgroup) x)
    let q : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* (H ≃ₐ[base] H) := QuotientGroup.lift U.toSubgroup res hker
    have hq_surj : Function.Surjective q := fun g ↦ by
      obtain ⟨σ, rfl⟩ := hsurj g; exact ⟨QuotientGroup.mk σ, rfl⟩
    intro g₁ g₂
    obtain ⟨x₁, rfl⟩ := hq_surj g₁; obtain ⟨x₂, rfl⟩ := hq_surj g₂
    rw [← map_mul, ← map_mul, IsMulCommutative.is_comm.comm]
  have hB_stable : ∀ (g : H ≃ₐ[base] H) (w : New.FinPlace H),
      w ∈ (New.finite_natCast_mem (K := H) 2).toFinset →
      g • w ∈ (New.finite_natCast_mem (K := H) 2).toFinset := by
    intro g w hw
    rw [Set.Finite.mem_toFinset] at hw ⊢
    change (2 : 𝓞 H) ∈ (g • w).asIdeal
    have h : (2 : 𝓞 H) ∈ (GroundTheory.Global.AdeleBaseChange.comapPrime g.toRingEquiv (g • w)).asIdeal := by
      rw [GroundTheory.Global.AdeleBaseChange.comapPrime_eq_inv_smul, inv_smul_smul]; exact hw
    simpa only [GroundTheory.Global.AdeleBaseChange.comapPrime_asIdeal, Ideal.mem_comap, map_ofNat] using h
  have hBfix_eq : (↑Bfix : Set (New.FinPlace H)) = {w : New.FinPlace H | w.below base ∈ Sc} := by
    ext w
    simp only [Finset.mem_coe, Bfix, Set.mem_ofPred_eq, Sc, Finset.mem_image]
    constructor
    · intro hw; exact ⟨w, hw, rfl⟩
    · rintro ⟨w', hw', hbelow⟩
      have hw'_B := (Finset.mem_filter.1 hw').1
      have hw'_fix := (Finset.mem_filter.1 hw').2
      obtain ⟨g, hg⟩ := New.FinPlace.exists_gal_comap_eq hbelow
      have hg_smul : g⁻¹ • w' = w := by
        rw [← GroundTheory.Global.AdeleBaseChange.comapPrime_eq_inv_smul]; exact hg
      refine Finset.mem_filter.2 ⟨hg_smul ▸ hB_stable g⁻¹ w' hw'_B, ?_⟩
      rw [← hg_smul, ← mul_smul, hGal_comm (cmConjugation base H) g⁻¹, mul_smul, hw'_fix]
  refine ⟨hBfix_eq, fun v hv ↦ ?_⟩
  let g_c : Gal(New.Ω / base) := New.Selmer.conjPlus E
  have hres_gc : AlgEquiv.restrictNormalHom H g_c = cmConjugation base H := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    have h1 := g_c.restrictNormal_commutes H x
    have h2 : New.OddPart.twistAutLayerField (ℓ := 2) (E := E) b 1 true x = star x :=
      New.OddPart.twistAutLayerField_star b x
    exact h1.trans (congrArg Subtype.val h2)
  obtain ⟨w_v, hw_v, hw_v_below⟩ := v.isPlaceOver_placeOver.exists_above (L := H)
  have hw_v_Bfix : w_v ∈ Bfix := by
    have : w_v ∈ ({w : New.FinPlace H | w.below base ∈ Sc} : Set (New.FinPlace H)) :=
      show w_v.below base ∈ Sc from hw_v_below.symm ▸ hv
    rwa [← hBfix_eq, Finset.mem_coe] at this
  have hw_v_fix : cmConjugation base H • w_v = w_v := (Finset.mem_filter.1 hw_v_Bfix).2
  have hmove : New.IsPlaceOver (g_c • New.placeOver v) w_v := by
    intro x
    let g := AlgEquiv.restrictNormalHom H g_c
    let y := RingOfIntegers.mapRingHom (g⁻¹ : H ≃ₐ[base] H).toRingHom x
    have hy : g_c • algebraMap H New.Ω (y : H) = algebraMap H New.Ω (x : H) := by
      change g_c (algebraMap H New.Ω (y : H)) = _
      rw [← g_c.restrictNormal_commutes H]
      exact congrArg (algebraMap H New.Ω) (g.apply_symm_apply (x : H))
    have hyw : y ∈ w_v.asIdeal ↔ x ∈ w_v.asIdeal := by
      change x ∈ (GroundTheory.Global.AdeleBaseChange.comapPrime (g⁻¹ : H ≃ₐ[base] H).toRingEquiv w_v).asIdeal ↔ _
      rw [GroundTheory.Global.AdeleBaseChange.comapPrime_eq_inv_smul, inv_inv]
      change x ∈ (AlgEquiv.restrictNormalHom H g_c • w_v).asIdeal ↔ _
      rw [hres_gc, hw_v_fix]
    rw [← hy]
    exact (New.smul_apply_smul_lt_one_iff g_c).trans ((hw_v y).trans hyw)
  obtain ⟨u_el, hu_el⟩ := hmove.exists_smul U.toSubgroup hw_v
  refine ⟨u_el.1 * g_c, MulAction.mem_stabilizer_iff.2 (by rw [mul_smul]; exact hu_el), ?_⟩
  rw [map_mul, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff u_el.1).2 u_el.2, one_mul]
  rfl

/-- Helper: using the global `AbelianClassNumberMinus` algebra instance, the analytic formula on
`H = layerField 2 E b` with `Bfix` and `prime` equals the exact ratio of ray class numbers times
`2 ^ (Bfix.card + Fintype.card (InfinitePlace H) - 1)`. -/
private theorem dyadic_layer_ana_on_bfix (b : ℕ) (prime : New.FinPlace base)
    {η : Ideal (𝓞 base) →* ℤ} (hη : New.OddPart.IsRelSymbol 2 E η) (hηq : η prime.asIdeal ≠ 0)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 base) ∈ prime.asIdeal → Module.finrank ℚ base + 1 < r) :
    let H := New.OddPart.layerField 2 E b
    let Hplus := maximalRealSubfield H
    let belowHp := New.FinPlace.below Hplus (L := H)
    let Bfix : Finset (New.FinPlace H) :=
      (New.finite_natCast_mem (K := H) 2).toFinset.filter fun w ↦ cmConjugation base H • w = w
    let Sc : Finset (New.FinPlace base) := Bfix.image (New.FinPlace.below base)
    let U := layerPlusSubgroup 2 E b
    let cU := layerPlusConj 2 E b
    let _ : Finite (Gal(New.Ω / base) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
    ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ cU ≠ 1),
        ((1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) prime.asIdeal * (prime.q : ℂ)) *
          (∏ v ∈ Sc, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ *
      (Nat.card (New.IdeleRayClassGroup Hplus (belowHp '' (↑Bfix : Set (New.FinPlace H)))
        (belowHp '' (New.OddPart.layerPlacesAbove 2 E b prime))) : ℝ) =
    (Nat.card (New.IdeleRayClassGroup H (↑Bfix : Set (New.FinPlace H))
        (New.OddPart.layerPlacesAbove 2 E b prime)) : ℝ) *
      (2 : ℝ) ^ (Bfix.card + Fintype.card (NumberField.InfinitePlace H) - 1) := by
  intro H Hplus belowHp Bfix Sc U cU hFinG hFintypeHom
  obtain ⟨hBfix_eq, hSc_c⟩ := dyadic_layer_fixed_places_global (E := E) b
  have hT_eq : ({w : New.FinPlace H | w.below base ∈ ({prime} : Finset (New.FinPlace base))} : Set (New.FinPlace H)) =
      New.OddPart.layerPlacesAbove 2 E b prime := by
    ext w
    simp only [Set.mem_ofPred_eq, Finset.mem_singleton, New.OddPart.layerPlacesAbove]
    exact (below_below_cm (K := base) (M := E) (L := H) w).symm ▸ Iff.rfl
  have hq2 : (2 : 𝓞 base) ∉ prime.asIdeal := by
    intro h2
    have hbad := hchar 2 Nat.prime_two (by simpa using h2)
    have hpos := Module.finrank_pos (R := ℚ) (M := base)
    omega
  have hDisj_Sc : Disjoint Sc {prime} := by
    rw [Finset.disjoint_singleton_right]
    intro hmem
    obtain ⟨w, hw, hw_below⟩ := Finset.mem_image.1 hmem
    have hw2 : w ∈ New.placesDividing H 2 := (Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 hw).1
    have hw_prime : w ∈ New.OddPart.layerPlacesAbove 2 E b prime := by
      rw [← hT_eq]; exact Finset.mem_singleton.2 hw_below
    exact Set.disjoint_left.1 (New.OddPart.disjoint_placesDividing_layerPlacesAbove hq2) hw2 hw_prime
  have hT_unr : ∀ v ∈ ({prime} : Finset (New.FinPlace base)),
      New.inertiaGroup Gal(New.Ω / base) (New.placeOver v) ≤ U.toSubgroup := by
    intro v hv; rw [Finset.mem_singleton.1 hv]
    exact (layerPlusHom_frob_eq_of_relSymbol hη b (v := prime) hηq).1
  have htf : ∀ ζ : Hˣ, IsOfFinOrder ζ →
      ζ ∈ raySUnits H {w : New.FinPlace H | w.below base ∈ Sc}
        {w : New.FinPlace H | w.below base ∈ ({prime} : Finset (New.FinPlace base))} → ζ = 1 := by
    intro ζ ht hm
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 ht
    have hsm : ζ ∈ New.smoothUnits H (New.OddPart.layerPlacesAbove 2 E b prime) := by
      intro w hw
      have h1 := hm.1 w (hT_eq.symm ▸ hw)
      rwa [← New.v_algebraMap_eq_valuation (w := w), map_sub, map_one]
    exact congrArg Subtype.val (New.OddPart.smoothUnits_torsionFree_above_prime (b := b) hη hηq hchar
      ⟨ζ, hsm⟩ n hn (Subtype.ext hpow))
  have hana := dyadic_layer_ana_formula (E := E) b Sc prime hDisj_Sc hT_unr hSc_c htf
  dsimp only at hana
  have hSHp_eq : ({wp : New.FinPlace Hplus | wp.below base ∈ Sc} : Set (New.FinPlace Hplus)) =
      belowHp '' (↑Bfix : Set (New.FinPlace H)) := by
    rw [hBfix_eq]
    ext wp
    constructor
    · intro hwp
      obtain ⟨w, hw⟩ := exists_finPlace_above_cm (L := H) wp
      refine ⟨w, ?_, hw⟩
      change w.below base ∈ Sc
      rw [← below_below_cm (M := Hplus), hw]
      exact hwp
    · rintro ⟨w, hw, rfl⟩
      change (w.below Hplus).below base ∈ Sc
      rw [below_below_cm]; exact hw
  have hTHp_eq : ({wp : New.FinPlace Hplus | wp.below base ∈ ({prime} : Finset (New.FinPlace base))} :
        Set (New.FinPlace Hplus)) =
      belowHp '' (New.OddPart.layerPlacesAbove 2 E b prime) := by
    rw [← hT_eq]
    ext wp
    constructor
    · intro hwp
      obtain ⟨w, hw⟩ := exists_finPlace_above_cm (L := H) wp
      refine ⟨w, ?_, hw⟩
      change w.below base ∈ ({prime} : Finset (New.FinPlace base))
      rw [← below_below_cm (M := Hplus), hw]
      exact hwp
    · rintro ⟨w, hw, rfl⟩
      change (w.below Hplus).below base ∈ ({prime} : Finset (New.FinPlace base))
      rw [below_below_cm]; exact hw
  rw [hSHp_eq, hTHp_eq, ← hBfix_eq, hT_eq, Set.ncard_coe_finset] at hana
  exact hana

private lemma cmConjugation_smul_eq_star (b : ℕ)
    (w : New.FinPlace (New.OddPart.layerField 2 E b)) :
    cmConjugation base (New.OddPart.layerField 2 E b) • w = star w := by
  let H := New.OddPart.layerField 2 E b
  apply HeightOneSpectrum.ext
  ext x
  have hc' := GroundTheory.Global.AdeleBaseChange.comapPrime_eq_inv_smul (cmConjugation base H)⁻¹ w
  rw [inv_inv] at hc'
  rw [← hc', New.mem_star_place]
  have hinv : (cmConjugation base H)⁻¹ = cmConjugation base H :=
    inv_eq_of_mul_eq_one_right (AlgEquiv.ext fun y ↦ star_star y)
  rw [hinv]
  rfl

private theorem dyadic_layer_ana_on_star (b : ℕ) (prime : New.FinPlace base)
    {η : Ideal (𝓞 base) →* ℤ} (hη : New.OddPart.IsRelSymbol 2 E η) (hηq : η prime.asIdeal ≠ 0)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 base) ∈ prime.asIdeal → Module.finrank ℚ base + 1 < r)
    (Bfix : Finset (New.FinPlace (New.OddPart.layerField 2 E b)))
    (hBfix : Bfix = (New.finite_natCast_mem (K := New.OddPart.layerField 2 E b) 2).toFinset.filter
      fun w ↦ star w = w)
    (Sc : Finset (New.FinPlace base))
    (hSc : Sc = Bfix.image (New.FinPlace.below base)) :
    let H := New.OddPart.layerField 2 E b
    let Hplus := maximalRealSubfield H
    let belowHp := New.FinPlace.below Hplus (L := H)
    let U := layerPlusSubgroup 2 E b
    let cU := layerPlusConj 2 E b
    let _ : Finite (Gal(New.Ω / base) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
    ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ cU ≠ 1),
        ((1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) prime.asIdeal * (prime.q : ℂ)) *
          (∏ v ∈ Sc, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ *
      (Nat.card (New.IdeleRayClassGroup Hplus (belowHp '' (↑Bfix : Set (New.FinPlace H)))
        (belowHp '' (New.OddPart.layerPlacesAbove 2 E b prime))) : ℝ) =
    (Nat.card (New.IdeleRayClassGroup H (↑Bfix : Set (New.FinPlace H))
        (New.OddPart.layerPlacesAbove 2 E b prime)) : ℝ) *
      (2 : ℝ) ^ (Bfix.card + Fintype.card (NumberField.InfinitePlace H) - 1) := by
  have hB : Bfix = (New.finite_natCast_mem (K := New.OddPart.layerField 2 E b) 2).toFinset.filter
      fun w ↦ cmConjugation base (New.OddPart.layerField 2 E b) • w = w := by
    rw [hBfix]
    exact Finset.filter_congr fun w _ ↦ by rw [cmConjugation_smul_eq_star]
  subst hSc hB
  exact dyadic_layer_ana_on_bfix (E := E) b prime hη hηq hchar

end DyadicLayerAnalyticHelper

section DyadicLayerCaller

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
local instance dyadicConeThePrime2 : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
local notation "base" => maximalRealSubfield E
local instance dyadicConeBaseAlgebra (b : ℕ) : Algebra base (New.OddPart.layerField 2 E b) :=
  layerBaseAlgebra b

open scoped IsMulCommutative in
local instance dyadicConeCommGroup (b : ℕ) :
    CommGroup (New.OddPart.layerField 2 E b ≃ₐ[base] New.OddPart.layerField 2 E b) :=
  { (inferInstance : Group (New.OddPart.layerField 2 E b ≃ₐ[base] New.OddPart.layerField 2 E b)) with
    mul_comm := by
      let := isAbelianGalois_layer_over_real (ℓ := 2) (E := E) b
      exact mul_comm }

/-- **ACTUAL DYADIC CYCLOTOMIC-LAYER H5 CALLER (`DyadicLayerIndex.lean` + `RitterWeissLayerFitting.lean`):**
on the actual dyadic cyclotomic layer `H = layerField 2 E b` over `F = maximalRealSubfield E`
with `Bfix = cmFixedPlaces F (dyadicPlaces b)` and smoothing prime `prime` (matching
`DyadicLayerIndex.dyadic_layer_fixed_cone_class_number` VERBATIM!):
1. `(Nat.card (M ⧸ normImage c M) : ℝ) = ‖∏_{ψ odd} ((1 - ψ(prime) * N prime) * (∏_{v ∈ Sc} (1 - ψ(v))) * L_F(0, ψ))‖`;
2. `Nat.card (minusGroupRing ℤ_[2] G c ⊗[ℤ[G]] M) = 2 ^ (Nat.card (M ⧸ normImage c M)).factorization 2`;
3. `Module.length ℤ_[2] (minusGroupRing ℤ_[2] G c ⊗[ℤ[G]] M) = ((Nat.card (M ⧸ normImage c M)).factorization 2 : ℕ∞)`. -/
theorem dyadic_layer_fixed_cone_card_and_length_eq (b : ℕ)
    (prime : New.FinPlace base)
    {η : Ideal (𝓞 base) →* ℤ} (hη : New.OddPart.IsRelSymbol 2 E η) (hηq : η prime.asIdeal ≠ 0)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 base) ∈ prime.asIdeal →
      Module.finrank ℚ base + 1 < r)
    (z : New.Z2 (galoisClassRep base (New.OddPart.layerField 2 E b)))
    (p : ∀ j, New.Z2 (orbitLocalRep (F := base)
      (cmFixedPlaces base (dyadicPlaces (E := E) b))
      (Finset.univ : Finset (InfinitePlace (New.OddPart.layerField 2 E b)))
      (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b) (Finset.mem_univ _))) j))
    (h : ∀ j, CompatibleClasses (p j) z
      (subgroupIncl (orbitDecomposition (F := base)
        (cmFixedPlaces base (dyadicPlaces (E := E) b))
        (Finset.univ : Finset (InfinitePlace (New.OddPart.layerField 2 E b)))
        (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b) (Finset.mem_univ _))) j))
      (orbitEmbedding (F := base)
        (cmFixedPlaces base (dyadicPlaces (E := E) b))
        (Finset.univ : Finset (InfinitePlace (New.OddPart.layerField 2 E b)))
        (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b) (Finset.mem_univ _))) j)) :
    let H := New.OddPart.layerField 2 E b
    let Bfix := cmFixedPlaces base (dyadicPlaces (E := E) b)
    let u := cmFixedResidualCoefficient (dyadicPlaces (E := E) b) (dyadicPlaces_stable (E := E) b)
      (New.OddPart.layerPlacesAbove 2 E b prime) (layerSmoothing_stable (E := E) b prime)
    let M := AssembledModule z
      (orbitDecomposition (F := base) Bfix (Finset.univ : Finset (InfinitePlace H))
        (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b) (Finset.mem_univ _))))
      p
      (orbitEmbedding (F := base) Bfix (Finset.univ : Finset (InfinitePlace H))
        (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b) (Finset.mem_univ _))))
      h u
    let c := layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
    let U := layerPlusSubgroup 2 E b
    let cU := layerPlusConj 2 E b
    let Sc : Finset (New.FinPlace base) := Bfix.image (New.FinPlace.below base)
    let _ : Finite (Gal(New.Ω / base) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
    ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ cU ≠ 1),
        ((1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) prime.asIdeal * (prime.q : ℂ)) *
          (∏ v ∈ Sc, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ =
      (Nat.card (M ⧸ normImage c M) : ℝ) ∧
    (letI : Algebra ℤ[H ≃ₐ[base] H] (minusGroupRing ℤ_[2] (H ≃ₐ[base] H) c) := minusScalarAlgebra ℤ_[2] c;
      Nat.card (minusGroupRing ℤ_[2] (H ≃ₐ[base] H) c ⊗[ℤ[H ≃ₐ[base] H]] M) =
        2 ^ (Nat.card (M ⧸ normImage c M)).factorization 2 ∧
      Module.length ℤ_[2] (minusGroupRing ℤ_[2] (H ≃ₐ[base] H) c ⊗[ℤ[H ≃ₐ[base] H]] M) =
        ((Nat.card (M ⧸ normImage c M)).factorization 2 : ℕ∞)) := by
  intro H Bfix u M c U cU Sc hFinG hFintypeHom
  let Hplus := maximalRealSubfield H
  let belowHp := New.FinPlace.below Hplus (L := H)
  have halg := dyadic_layer_fixed_cone_class_number b prime hη hηq hchar z p h
  dsimp only at halg
  have hBfix_star : Bfix = (New.finite_natCast_mem (K := H) 2).toFinset.filter fun w ↦ star w = w := by
    refine Finset.filter_congr fun w _ ↦ ?_
    have hsmul : cmConjugation base H • w = star w := by
      apply HeightOneSpectrum.ext
      ext x
      have hc' := GroundTheory.Global.AdeleBaseChange.comapPrime_eq_inv_smul (cmConjugation base H)⁻¹ w
      rw [inv_inv] at hc'
      rw [← hc', New.mem_star_place]
      have hinv : (cmConjugation base H)⁻¹ = cmConjugation base H :=
        inv_eq_of_mul_eq_one_right (AlgEquiv.ext fun y ↦ star_star y)
      rw [hinv]
      rfl
    rw [hsmul]
  have hana := dyadic_layer_ana_on_star (E := E) b prime hη hηq hchar Bfix hBfix_star Sc (by
    refine Finset.image_congr fun w _ ↦ ?_
    apply HeightOneSpectrum.ext; ext x; rfl)
  dsimp only at hana
  have hfin_Hp : Finite (New.IdeleRayClassGroup Hplus (belowHp '' (↑Bfix : Set (New.FinPlace H)))
      (belowHp '' (New.OddPart.layerPlacesAbove 2 E b prime))) :=
    New.finite_ideleRayClassGroup ((New.OddPart.finite_layerPlacesAbove b prime).image belowHp)
  have hHp_pos : (0 : ℝ) < (Nat.card (New.IdeleRayClassGroup Hplus (belowHp '' (↑Bfix : Set (New.FinPlace H)))
      (belowHp '' (New.OddPart.layerPlacesAbove 2 E b prime))) : ℝ) :=
    Nat.cast_pos.2 Nat.card_pos
  have halg_R : (Nat.card (M ⧸ normImage c M) : ℝ) *
        (Nat.card (New.IdeleRayClassGroup Hplus (belowHp '' (↑Bfix : Set (New.FinPlace H)))
          (belowHp '' (New.OddPart.layerPlacesAbove 2 E b prime))) : ℝ) =
      (Nat.card (New.IdeleRayClassGroup H (↑Bfix : Set (New.FinPlace H))
          (New.OddPart.layerPlacesAbove 2 E b prime)) : ℝ) *
        (2 : ℝ) ^ (Bfix.card + Fintype.card (InfinitePlace H) - 1) := by
    exact_mod_cast halg
  have hcard_cone : ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ cU ≠ 1),
        ((1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) prime.asIdeal * (prime.q : ℂ)) *
          (∏ v ∈ Sc, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ =
      (Nat.card (M ⧸ normImage c M) : ℝ) :=
    mul_right_cancel₀ hHp_pos.ne' (hana.trans halg_R.symm)
  have hfin_H : Finite (New.IdeleRayClassGroup H (↑Bfix : Set (New.FinPlace H))
      (New.OddPart.layerPlacesAbove 2 E b prime)) :=
    New.finite_ideleRayClassGroup (New.OddPart.finite_layerPlacesAbove b prime)
  have hpos_M : 0 < Nat.card (M ⧸ normImage c M) :=
    Nat.pos_of_mul_pos_right (halg.symm ▸ Nat.mul_pos Nat.card_pos (by positivity))
  have hfin_M : Finite (M ⧸ normImage c M) := Nat.finite_of_card_ne_zero hpos_M.ne'
  refine ⟨hcard_cone, ?_⟩
  let _ : Algebra ℤ[H ≃ₐ[base] H] (minusGroupRing ℤ_[2] (H ≃ₐ[base] H) c) := minusScalarAlgebra ℤ_[2] c
  let eLin : (minusGroupRing ℤ_[2] (H ≃ₐ[base] H) c ⊗[ℤ[H ≃ₐ[base] H]] M) ≃ₗ[ℤ_[2]]
      (ℤ_[2] ⊗[ℤ] (M ⧸ normImage c M)) :=
    minusModuleCoefficientLinear ℤ_[2] c M
  refine ⟨?_, ?_⟩
  · rw [Nat.card_congr eLin.toEquiv]
    exact card_padicInt_tensor_finite_eq_pow_factorization 2 (M ⧸ normImage c M)
  · rw [eLin.length_eq]
    exact length_padicInt_tensor_finite_eq_factorization 2 (M ⧸ normImage c M)

end DyadicLayerCaller

end New.BrumerStark
