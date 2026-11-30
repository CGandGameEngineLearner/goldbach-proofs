import Lib.General.Algebra.FittingIdealInclusionEquality
import Lib.General.Algebra.FittingIdealTensor
import Lib.General.Algebra.LengthOverFiniteFree
import Lib.General.NumberTheory.CoefficientRings
import New.Congruences.BrumerStark.CharacterGroupRing
import New.Congruences.BrumerStark.LayerSmoothingIndex
import New.Congruences.BrumerStark.RibetComponentPresentation
import New.Congruences.BrumerStark.SelmerRemovedPlaces
import New.Congruences.FirstOrder.RibetLayerGenerator
import New.Congruences.FirstOrder.RitterWeissLayerGroup
import New.Congruences.FirstOrder.RitterWeissMinusCoefficients

/-!
# Unified Layer Group-Ring Identifications & Odd/Dyadic `RibetIndexComparison` Producers

This file supplies the equivariant group-ring identifications and DVR length / `RibetIndexComparison`
producers needed by BOTH the dyadic (`ERH.DKSWAtTwoInput k`) and odd (`ERH.DasguptaKakdeOddInput k`)
Brumer–Stark assemblies:

* **Part 3 — Unified equivariant Galois-group & minus-group-ring identifications (ALL primes `ℓ`,
  including `ℓ = 2`):**
  - `New.BrumerStark.layerPlusQuotEquivLabel` & `New.BrumerStark.layerPlusQuotEquivAut`:
    canonical isomorphism `(Gal(Ω / E⁺) ⧸ layerPlusSubgroup ℓ E b) ≃* (layerField ℓ E b ≃ₐ[E⁺] layerField ℓ E b)`
    identifying `AbelianClassNumberMinus`, `RitterWeissLayerGroup`, and `LayerClassDuality`;
  - `New.BrumerStark.layerLabelSubgroupEquivCycProd`, `New.BrumerStark.layerAutEquivCycProd`, and
    `New.BrumerStark.layerPlusQuotEquivCycProd`: exact direct-product splitting
    `Gal(H_b / E⁺) ≃* (cyclotomicCharMod Ω (ℓ^b)).range × ℤˣ` sending `c = layerAction b 1 true`
    to `(1, -1)` for EVERY prime `ℓ` (including `ℓ = 2`) and EVERY layer `b : ℕ`;
  - `New.BrumerStark.minusGroupRingProdUnitsIntEquiv` & `New.BrumerStark.minusGroupRingLayerEquivCyc`:
    exact `O`-algebra isomorphism `minusGroupRing O (H_b ≃ₐ[E⁺] H_b) c ≃ₐ[O] O[(cyc).range]` over
    EVERY commutative ring `O` (including `ℤ`, `ℤ_[ℓ]`, `ℤ_[2]`, with NO division by `2`), sending
    `inverseClassTheta` directly to `groupRingInvolution D.thetaSharp` (`RibetLayerGenerator`);
  - `New.BrumerStark.oddCharEquivCycChar` & `New.BrumerStark.sum_qzToComplex_cyc_signed_eq_layerPlus`:
    exact character-evaluation dictionary matching `O[(cyc).range]` with `Gal(H_b / E⁺)` odd characters.

* **Part 4 — Group-ring norm ↔ character product, `ℤ_[ℓ]`-length, & direct
  `ERH.DKRibet.RibetIndexComparison` producers for BOTH the dyadic cone AND the odd Selmer module.**
-/

noncomputable section

open IsDedekindDomain NumberField Set Subgroup Units QuotientGroup
open scoped Classical Pointwise MonoidAlgebra TensorProduct New.OddPart.RitterWeiss.Tate.DiscreteCoefficients

namespace New.BrumerStark

/-! ## Part 3: Unified equivariant Galois-group & minus-group-ring identifications -/

section MinusGroupRingAlgebra

/-- **General minus-group-ring splitting (valid over ANY `CommRing O`, incl. `ℤ` and `ℤ_[2]`):**
`minusGroupRing O (Γ × ℤˣ) (1, -1) ≃ₐ[O] O[Γ]`, sending `[(a, 1)] ↦ [a]` and `[(a, -1)] ↦ -[a]`. -/
def minusGroupRingProdUnitsIntEquiv (O Γ : Type*) [CommRing O] [CommGroup Γ] :
    minusGroupRing O (Γ × ℤˣ) (1, -1) ≃ₐ[O] MonoidAlgebra O Γ := by
  let I : Ideal (MonoidAlgebra O (Γ × ℤˣ)) :=
    Ideal.span {MonoidAlgebra.single ((1 : Γ), (-1 : ℤˣ)) (1 : O) + 1}
  let f₀ : MonoidAlgebra O (Γ × ℤˣ) →ₐ[O] MonoidAlgebra O Γ :=
    MonoidAlgebra.lift O (MonoidAlgebra O Γ) (Γ × ℤˣ)
      { toFun := fun p ↦ ((p.2 : ℤ) : O) • MonoidAlgebra.single p.1 (1 : O)
        map_one' := by simp [MonoidAlgebra.one_def]
        map_mul' := fun p q ↦ by
          change (((p.2 * q.2 : ℤˣ) : ℤ) : O) • MonoidAlgebra.single (p.1 * q.1) (1 : O) =
            (((p.2 : ℤ) : O) • MonoidAlgebra.single p.1 (1 : O)) *
              (((q.2 : ℤ) : O) • MonoidAlgebra.single q.1 (1 : O))
          rw [smul_mul_smul_comm, MonoidAlgebra.single_mul_single, mul_one, Units.val_mul, Int.cast_mul] }
  have hf₀_single (p : Γ × ℤˣ) (r : O) :
      f₀ (MonoidAlgebra.single p r) = MonoidAlgebra.single p.1 (((p.2 : ℤ) : O) * r) := by
    rw [MonoidAlgebra.lift_single]
    change r • (((p.2 : ℤ) : O) • MonoidAlgebra.single p.1 (1 : O)) = _
    rw [smul_smul, MonoidAlgebra.smul_single, _root_.smul_eq_mul, mul_one, mul_comm]
  have hf₀_I : ∀ x ∈ I, f₀ x = 0 := by
    intro x hx
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨q, rfl⟩ := hx
    rw [map_mul]
    have h0 : f₀ (MonoidAlgebra.single ((1 : Γ), (-1 : ℤˣ)) (1 : O) + 1) = 0 := by
      rw [map_add, map_one, hf₀_single]
      simp [MonoidAlgebra.one_def]
    rw [h0, zero_mul]
  let fwd : minusGroupRing O (Γ × ℤˣ) (1, -1) →ₐ[O] MonoidAlgebra O Γ :=
    Ideal.Quotient.liftₐ I f₀ hf₀_I
  let bwd : MonoidAlgebra O Γ →ₐ[O] minusGroupRing O (Γ × ℤˣ) (1, -1) :=
    MonoidAlgebra.lift O (minusGroupRing O (Γ × ℤˣ) (1, -1)) Γ
      { toFun := fun a ↦ Ideal.Quotient.mk I (MonoidAlgebra.single (a, (1 : ℤˣ)) (1 : O))
        map_one' := by
          change Ideal.Quotient.mk I (MonoidAlgebra.single (1 : Γ × ℤˣ) (1 : O)) = 1
          rw [← MonoidAlgebra.one_def, map_one]
        map_mul' := fun a b ↦ by
          rw [← map_mul, MonoidAlgebra.single_mul_single, mul_one]
          rfl }
  have hbwd_single (a : Γ) (r : O) :
      bwd (MonoidAlgebra.single a r) = Ideal.Quotient.mk I (MonoidAlgebra.single (a, (1 : ℤˣ)) r) := by
    rw [MonoidAlgebra.lift_single]
    change r • Ideal.Quotient.mkₐ O I (MonoidAlgebra.single (a, (1 : ℤˣ)) (1 : O)) = _
    rw [← map_smul, MonoidAlgebra.smul_single, _root_.smul_eq_mul, mul_one]
    rfl
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.ext; intro x
    induction x using MonoidAlgebra.induction_on with
    | of a =>
      change fwd (bwd (MonoidAlgebra.single a 1)) = MonoidAlgebra.single a 1
      rw [hbwd_single]
      change f₀ (MonoidAlgebra.single (a, (1 : ℤˣ)) 1) = _
      rw [hf₀_single]; simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul r x hx => simp only [map_smul, hx]
  · apply Ideal.Quotient.algHom_ext
    apply AlgHom.ext; intro x
    induction x using MonoidAlgebra.induction_on with
    | of p =>
      rcases p with ⟨a, s⟩
      change bwd (f₀ (MonoidAlgebra.single (a, s) 1)) = Ideal.Quotient.mk I (MonoidAlgebra.single (a, s) 1)
      rw [hf₀_single, hbwd_single]
      rcases Int.units_eq_one_or s with rfl | rfl
      · simp
      · have hrel : Ideal.Quotient.mk I (MonoidAlgebra.single ((1 : Γ), (-1 : ℤˣ)) (1 : O)) = -1 := by
          rw [eq_neg_iff_add_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_add]
          exact (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.subset_span (Set.mem_singleton _))
        have hmul : Ideal.Quotient.mk I (MonoidAlgebra.single (a, (-1 : ℤˣ)) (1 : O)) =
            Ideal.Quotient.mk I (MonoidAlgebra.single (a, (1 : ℤˣ)) (1 : O)) *
              Ideal.Quotient.mk I (MonoidAlgebra.single ((1 : Γ), (-1 : ℤˣ)) (1 : O)) := by
          rw [← map_mul, MonoidAlgebra.single_mul_single, mul_one]
          congr 2
          ext <;> simp
        rw [hmul, hrel, mul_neg_one]
        simp [MonoidAlgebra.single_neg]
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul r x hx => simp only [map_smul, hx]

@[simp]
lemma minusGroupRingProdUnitsIntEquiv_mk_single (O Γ : Type*) [CommRing O] [CommGroup Γ]
    (a : Γ) (s : ℤˣ) (r : O) :
    minusGroupRingProdUnitsIntEquiv O Γ
      (Ideal.Quotient.mk _ (MonoidAlgebra.single (a, s) r)) =
      MonoidAlgebra.single a (((s : ℤ) : O) * r) := by
  unfold minusGroupRingProdUnitsIntEquiv
  change (MonoidAlgebra.lift O (MonoidAlgebra O Γ) (Γ × ℤˣ) _) (MonoidAlgebra.single (a, s) r) = _
  rw [MonoidAlgebra.lift_single]
  change r • (((s : ℤ) : O) • MonoidAlgebra.single a (1 : O)) = _
  rw [smul_smul, MonoidAlgebra.smul_single, _root_.smul_eq_mul, mul_one, mul_comm]

/-- Transport `minusGroupRing O G c` along any group isomorphism `e : G ≃* G'`. -/
def minusGroupRingCongr (O : Type*) [CommRing O] {G G' : Type*} [CommGroup G] [CommGroup G']
    (e : G ≃* G') (c : G) :
    minusGroupRing O G c ≃ₐ[O] minusGroupRing O G' (e c) := by
  let eAlg : MonoidAlgebra O G ≃ₐ[O] MonoidAlgebra O G' :=
    AlgEquiv.ofAlgHom
      (MonoidAlgebra.mapDomainAlgHom O O e.toMonoidHom)
      (MonoidAlgebra.mapDomainAlgHom O O e.symm.toMonoidHom)
      (AlgHom.ext fun x ↦ by
        induction x using MonoidAlgebra.induction_on with
        | of g => change MonoidAlgebra.mapDomain e (MonoidAlgebra.mapDomain e.symm (MonoidAlgebra.single g 1)) = _; simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | smul r a ha => simp only [map_smul, ha])
      (AlgHom.ext fun x ↦ by
        induction x using MonoidAlgebra.induction_on with
        | of g => change MonoidAlgebra.mapDomain e.symm (MonoidAlgebra.mapDomain e (MonoidAlgebra.single g 1)) = _; simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | smul r a ha => simp only [map_smul, ha])
  have hmap : Ideal.span {MonoidAlgebra.single (e c) (1 : O) + 1} =
      (Ideal.span {MonoidAlgebra.single c (1 : O) + 1}).map (eAlg.toRingEquiv : MonoidAlgebra O G →+* MonoidAlgebra O G') := by
    rw [Ideal.map_span, Set.image_singleton]
    congr 2
    change MonoidAlgebra.single (e c) (1 : O) + 1 = eAlg (MonoidAlgebra.single c (1 : O) + 1)
    rw [map_add, map_one]
    change MonoidAlgebra.single (e c) (1 : O) + 1 =
      MonoidAlgebra.mapDomainAlgHom O O e.toMonoidHom (MonoidAlgebra.single c (1 : O)) + 1
    simp
  refine AlgEquiv.ofRingEquiv (f := Ideal.quotientEquiv _ _ eAlg.toRingEquiv hmap) fun r ↦ ?_
  change Ideal.Quotient.mk _ (eAlg (algebraMap O (MonoidAlgebra O G) r)) =
    Ideal.Quotient.mk _ (algebraMap O (MonoidAlgebra O G') r)
  rw [eAlg.commutes]

@[simp]
lemma minusGroupRingCongr_mk_single (O : Type*) [CommRing O] {G G' : Type*} [CommGroup G]
    [CommGroup G'] (e : G ≃* G') (c g : G) (r : O) :
    minusGroupRingCongr O e c (Ideal.Quotient.mk _ (MonoidAlgebra.single g r)) =
      Ideal.Quotient.mk _ (MonoidAlgebra.single (e g) r) := by
  change Ideal.Quotient.mk _ (MonoidAlgebra.mapDomainAlgHom O O e.toMonoidHom
    (MonoidAlgebra.single g r)) = _
  simp

end MinusGroupRingAlgebra

/-- Canonical `CommGroup` structure on `Gal(layerField ℓ E b / E⁺)`. -/
@[instance_reducible]
def layerAutCommGroup (ℓ : ℕ) [New.ThePrime ℓ] (E : Type) [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω] (b : ℕ) :
    letI : Algebra (maximalRealSubfield E) (New.OddPart.layerField ℓ E b) :=
      New.OddPart.RitterWeiss.Tate.layerBaseAlgebra b
    CommGroup (New.OddPart.layerField ℓ E b ≃ₐ[maximalRealSubfield E]
      New.OddPart.layerField ℓ E b) :=
  letI : Algebra (maximalRealSubfield E) (New.OddPart.layerField ℓ E b) :=
    New.OddPart.RitterWeiss.Tate.layerBaseAlgebra b
  { (inferInstance : Group _) with
    mul_comm := by
      open scoped IsMulCommutative in
      let := New.OddPart.RitterWeiss.Tate.isAbelianGalois_layer_over_real (ℓ := ℓ) (E := E) b
      exact mul_comm }

section UnifiedLayerGalois

variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E] [IsCMField E]
  [Algebra E New.Ω]

local notation "baseF" => maximalRealSubfield E
local notation "H_b(" b ")" => New.OddPart.layerField ℓ E b
local instance (b : ℕ) : Algebra baseF (H_b(b)) := New.OddPart.RitterWeiss.Tate.layerBaseAlgebra b
local instance (b : ℕ) : CommGroup (H_b(b) ≃ₐ[baseF] H_b(b)) := layerAutCommGroup ℓ E b

private lemma neZero_prime_pow (b : ℕ) : NeZero (ℓ ^ b) :=
  ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩

/-- `layerPlusHom ℓ E b (conjPlus E * toGalPlus E g) = layerClass ℓ E b g true`. -/
lemma layerPlusHom_conjPlus_mul_toGalPlus (b : ℕ) (g : Gal(New.Ω / E)) :
    layerPlusHom ℓ E b (New.Selmer.conjPlus E * New.Selmer.toGalPlus E g) =
      New.OddPart.layerClass ℓ E b g true := by
  have _ : NeZero (ℓ ^ b) := neZero_prime_pow b
  rw [map_mul, layerPlusHom_conjPlus, layerPlusHom_toGalPlus]
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · simp [New.OddPart.layerClass]
  · simp [New.OddPart.layerClass]

/-- Canonical isomorphism between `AbelianClassNumberMinus`'s quotient
`Gal(Ω / E⁺) ⧸ layerPlusSubgroup ℓ E b` and `RitterWeissLayerGroup`'s `layerLabelSubgroup ℓ E b`. -/
def layerPlusQuotEquivLabel (b : ℕ) :
    (Gal(New.Ω / baseF) ⧸ (layerPlusSubgroup ℓ E b).toSubgroup) ≃*
      New.OddPart.RitterWeiss.Tate.layerLabelSubgroup (ℓ := ℓ) (E := E) b := by
  refine MulEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨layerPlusEmb ℓ E b x, by
         induction x using QuotientGroup.induction_on with
         | H σ =>
           rw [layerPlusEmb_mk]
           by_cases hσ : σ ∈ (New.Selmer.toGalPlus E).range
           · obtain ⟨g, rfl⟩ := hσ
             exact ⟨g, false, (layerPlusHom_toGalPlus b g).symm⟩
           · have hcg : New.Selmer.conjPlus E * σ ∈ (New.Selmer.toGalPlus E).range :=
               (Subgroup.mul_mem_iff_of_index_two New.Selmer.index_range_toGalPlus).2
                 (iff_of_false (New.Selmer.notMem_range_toGalPlus New.Selmer.isComplexConj_conjPlus) hσ)
             obtain ⟨g, hg⟩ := hcg
             have hσ_eq : σ = New.Selmer.conjPlus E * New.Selmer.toGalPlus E g := by
               rw [hg, ← mul_assoc, New.Selmer.conjPlus_mul_self, one_mul]
             rw [hσ_eq]
             exact ⟨g, true, (layerPlusHom_conjPlus_mul_toGalPlus b g).symm⟩⟩
       map_one' := Subtype.ext (map_one (layerPlusEmb ℓ E b))
       map_mul' := fun x y ↦ Subtype.ext (map_mul (layerPlusEmb ℓ E b) x y) } :
      (Gal(New.Ω / baseF) ⧸ (layerPlusSubgroup ℓ E b).toSubgroup) →*
        New.OddPart.RitterWeiss.Tate.layerLabelSubgroup (ℓ := ℓ) (E := E) b)
    ⟨fun x y h ↦ layerPlusEmb_injective b (congrArg Subtype.val h), ?_⟩
  rintro ⟨r, g, ε, rfl⟩
  cases ε
  · refine ⟨QuotientGroup.mk (New.Selmer.toGalPlus E g), Subtype.ext ?_⟩
    exact layerPlusHom_toGalPlus b g
  · refine ⟨QuotientGroup.mk (New.Selmer.conjPlus E * New.Selmer.toGalPlus E g), Subtype.ext ?_⟩
    exact layerPlusHom_conjPlus_mul_toGalPlus b g

@[simp]
lemma layerPlusQuotEquivLabel_val (b : ℕ)
    (x : Gal(New.Ω / baseF) ⧸ (layerPlusSubgroup ℓ E b).toSubgroup) :
    (layerPlusQuotEquivLabel b x).1 = layerPlusEmb ℓ E b x := rfl

/-- **Canonical equivariant isomorphism `Gal(Ω / E⁺) ⧸ layerPlusSubgroup ℓ E b ≃* (H_b ≃ₐ[E⁺] H_b)`**
bridging `AbelianClassNumberMinus` and `RitterWeissLayerGroup` / `DyadicLayerIndex`. -/
def layerPlusQuotEquivAut (b : ℕ) :
    (Gal(New.Ω / baseF) ⧸ (layerPlusSubgroup ℓ E b).toSubgroup) ≃* (H_b(b) ≃ₐ[baseF] H_b(b)) :=
  (layerPlusQuotEquivLabel b).trans (New.OddPart.RitterWeiss.Tate.layerLabelEquiv (ℓ := ℓ) b).symm

lemma layerLabelEquiv_layerPlusQuotEquivAut (b : ℕ)
    (x : Gal(New.Ω / baseF) ⧸ (layerPlusSubgroup ℓ E b).toSubgroup) :
    (New.OddPart.RitterWeiss.Tate.layerLabelEquiv (ℓ := ℓ) b (layerPlusQuotEquivAut b x)).1 =
      layerPlusEmb ℓ E b x := by
  simp [layerPlusQuotEquivAut]

lemma layerPlusQuotEquivAut_conj (b : ℕ) :
    layerPlusQuotEquivAut (ℓ := ℓ) (E := E) b (layerPlusConj ℓ E b) =
      New.OddPart.RitterWeiss.Tate.layerAction (ℓ := ℓ) b (1 : Gal(New.Ω / E)) true := by
  apply (New.OddPart.RitterWeiss.Tate.layerLabelEquiv (ℓ := ℓ) b).injective
  apply Subtype.ext
  rw [layerLabelEquiv_layerPlusQuotEquivAut, New.OddPart.RitterWeiss.Tate.layerLabelEquiv_apply]
  have _ : NeZero (ℓ ^ b) := neZero_prime_pow b
  unfold layerPlusConj
  rw [layerPlusEmb_mk, layerPlusHom_conjPlus]
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · simp [New.OddPart.layerClass]
  · simp [New.OddPart.layerClass]

lemma layerPlusQuotEquivAut_mk_toGalPlus (b : ℕ) (g : Gal(New.Ω / E)) :
    layerPlusQuotEquivAut (ℓ := ℓ) (E := E) b (QuotientGroup.mk (New.Selmer.toGalPlus E g)) =
      New.OddPart.RitterWeiss.Tate.layerAction (ℓ := ℓ) b g false := by
  apply (New.OddPart.RitterWeiss.Tate.layerLabelEquiv (ℓ := ℓ) b).injective
  apply Subtype.ext
  rw [layerLabelEquiv_layerPlusQuotEquivAut, New.OddPart.RitterWeiss.Tate.layerLabelEquiv_apply,
    layerPlusEmb_mk, layerPlusHom_toGalPlus]

/-- **Universal direct-product splitting of `layerLabelSubgroup ℓ E b`** (valid for EVERY prime `ℓ`,
INCLUDING `ℓ = 2`, and EVERY layer `b : ℕ`!):
`layerLabelSubgroup ℓ E b ≃* (cyclotomicCharMod Ω (ℓ ^ b)).range × ℤˣ`, sending
`(a, 1) ↦ (a, 1)` and `(-a, -1) ↦ (a, -1)` (so complex conjugation `(-1, -1)` maps to `(1, -1)`). -/
def layerLabelSubgroupEquivCycProd (b : ℕ) :
    letI : NeZero (ℓ ^ b) := neZero_prime_pow b
    New.OddPart.RitterWeiss.Tate.layerLabelSubgroup (ℓ := ℓ) (E := E) b ≃*
      ((New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b)).range × ℤˣ) := by
  letI : NeZero (ℓ ^ b) := neZero_prime_pow b
  let cyc := New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b)
  let fwd : (cyc.range × ℤˣ) →* New.OddPart.RitterWeiss.Tate.layerLabelSubgroup (ℓ := ℓ) (E := E) b :=
    { toFun := fun p ↦
        ⟨(if p.2 = 1 then p.1.1 else -p.1.1, p.2), by
          obtain ⟨g, hg⟩ := p.1.2
          rcases Int.units_eq_one_or p.2 with h1 | hneg
          · refine ⟨g, false, ?_⟩
            simp only [New.OddPart.layerClass, Bool.cond_false, mul_one, h1, ↓reduceIte]
            exact Prod.ext hg rfl
          · refine ⟨g, true, ?_⟩
            have hne : (-1 : ℤˣ) ≠ 1 := by decide
            simp only [New.OddPart.layerClass, Bool.cond_true, hneg, hne, ↓reduceIte, mul_neg, mul_one]
            exact Prod.ext (congrArg Neg.neg hg) rfl⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun p q ↦ Subtype.ext (by
        rcases Int.units_eq_one_or p.2 with hp | hp <;> rcases Int.units_eq_one_or q.2 with hq | hq
        · simp [hp, hq]
        · have hne : (-1 : ℤˣ) ≠ 1 := by decide
          simp [hp, hq, hne]
        · have hne : (-1 : ℤˣ) ≠ 1 := by decide
          simp [hp, hq, hne]
        · have hne : (-1 : ℤˣ) ≠ 1 := by decide
          simp [hp, hq, hne]) }
  refine (MulEquiv.ofBijective fwd ⟨?_, ?_⟩).symm
  · intro p q h
    have h1 := congrArg (fun x ↦ x.1.1) h
    have h2 : p.2 = q.2 := congrArg (fun x ↦ x.1.2) h
    refine Prod.ext (Subtype.ext ?_) h2
    rcases Int.units_eq_one_or p.2 with hp | hp
    · simp only [fwd, MonoidHom.coe_mk, OneHom.coe_mk, hp, ← h2, ↓reduceIte] at h1
      exact h1
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp only [fwd, MonoidHom.coe_mk, OneHom.coe_mk, ← h2, hp, hne, ↓reduceIte] at h1
      exact neg_injective h1
  · rintro ⟨r, g, ε, rfl⟩
    cases ε
    · refine ⟨(cyc.rangeRestrict g, 1), Subtype.ext ?_⟩
      simp [fwd, New.OddPart.layerClass, cyc]
    · refine ⟨(cyc.rangeRestrict g, -1), Subtype.ext ?_⟩
      have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp [fwd, New.OddPart.layerClass, cyc, hne]

omit [NumberField E] [IsCMField E] in
lemma layerLabelSubgroupEquivCycProd_symm_val (b : ℕ)
    (a : letI : NeZero (ℓ ^ b) := neZero_prime_pow b
         (New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b)).range) (s : ℤˣ) :
    letI : NeZero (ℓ ^ b) := neZero_prime_pow b
    ((layerLabelSubgroupEquivCycProd (ℓ := ℓ) (E := E) b).symm (a, s)).1 =
      (if s = 1 then a.1 else -a.1, s) := rfl

/-- **Universal direct-product splitting of `Gal(H_b / E⁺)`** (valid for ALL primes `ℓ` incl. `ℓ = 2`!):
`(H_b ≃ₐ[E⁺] H_b) ≃* (cyclotomicCharMod Ω (ℓ ^ b)).range × ℤˣ`. -/
def layerAutEquivCycProd (b : ℕ) :
    letI : NeZero (ℓ ^ b) := neZero_prime_pow b
    (H_b(b) ≃ₐ[baseF] H_b(b)) ≃*
      ((New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b)).range × ℤˣ) :=
  (New.OddPart.RitterWeiss.Tate.layerLabelEquiv (ℓ := ℓ) b).trans
    (layerLabelSubgroupEquivCycProd (ℓ := ℓ) (E := E) b)

/-- **Universal direct-product splitting of `Gal(Ω / E⁺) ⧸ layerPlusSubgroup ℓ E b`:**
`(Gal(Ω / E⁺) ⧸ layerPlusSubgroup ℓ E b) ≃* (cyclotomicCharMod Ω (ℓ ^ b)).range × ℤˣ`. -/
def layerPlusQuotEquivCycProd (b : ℕ) :
    letI : NeZero (ℓ ^ b) := neZero_prime_pow b
    (Gal(New.Ω / baseF) ⧸ (layerPlusSubgroup ℓ E b).toSubgroup) ≃*
      ((New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b)).range × ℤˣ) :=
  (layerPlusQuotEquivLabel (ℓ := ℓ) (E := E) b).trans
    (layerLabelSubgroupEquivCycProd (ℓ := ℓ) (E := E) b)

lemma layerAutEquivCycProd_layerAction_false (b : ℕ) (g : Gal(New.Ω / E)) :
    letI : NeZero (ℓ ^ b) := neZero_prime_pow b
    layerAutEquivCycProd (ℓ := ℓ) (E := E) b
      (New.OddPart.RitterWeiss.Tate.layerAction (ℓ := ℓ) b g false) =
      ((New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b)).rangeRestrict g, 1) := by
  let : NeZero (ℓ ^ b) := neZero_prime_pow b
  apply (layerLabelSubgroupEquivCycProd (ℓ := ℓ) (E := E) b).symm.injective
  apply Subtype.ext
  simp only [layerAutEquivCycProd, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rw [New.OddPart.RitterWeiss.Tate.layerLabelEquiv_apply, layerLabelSubgroupEquivCycProd_symm_val]
  simp [New.OddPart.layerClass]

lemma layerAutEquivCycProd_layerAction_true (b : ℕ) (g : Gal(New.Ω / E)) :
    letI : NeZero (ℓ ^ b) := neZero_prime_pow b
    layerAutEquivCycProd (ℓ := ℓ) (E := E) b
      (New.OddPart.RitterWeiss.Tate.layerAction (ℓ := ℓ) b g true) =
      ((New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b)).rangeRestrict g, -1) := by
  let : NeZero (ℓ ^ b) := neZero_prime_pow b
  apply (layerLabelSubgroupEquivCycProd (ℓ := ℓ) (E := E) b).symm.injective
  apply Subtype.ext
  simp only [layerAutEquivCycProd, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rw [New.OddPart.RitterWeiss.Tate.layerLabelEquiv_apply, layerLabelSubgroupEquivCycProd_symm_val]
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  simp [New.OddPart.layerClass, hne]

lemma layerAutEquivCycProd_conj (b : ℕ) :
    letI : NeZero (ℓ ^ b) := neZero_prime_pow b
    layerAutEquivCycProd (ℓ := ℓ) (E := E) b
      (New.OddPart.RitterWeiss.Tate.layerAction (ℓ := ℓ) b (1 : Gal(New.Ω / E)) true) = (1, -1) := by
  let : NeZero (ℓ ^ b) := neZero_prime_pow b
  rw [layerAutEquivCycProd_layerAction_true, map_one]

lemma layerPlusQuotEquivCycProd_conj (b : ℕ) :
    letI : NeZero (ℓ ^ b) := neZero_prime_pow b
    layerPlusQuotEquivCycProd (ℓ := ℓ) (E := E) b (layerPlusConj ℓ E b) = (1, -1) := by
  let : NeZero (ℓ ^ b) := neZero_prime_pow b
  have h : layerPlusQuotEquivCycProd (ℓ := ℓ) (E := E) b (layerPlusConj ℓ E b) =
      layerAutEquivCycProd (ℓ := ℓ) (E := E) b
        (layerPlusQuotEquivAut (ℓ := ℓ) (E := E) b (layerPlusConj ℓ E b)) := by
    simp [layerPlusQuotEquivCycProd, layerAutEquivCycProd, layerPlusQuotEquivAut]
  rw [h, layerPlusQuotEquivAut_conj, layerAutEquivCycProd_conj]

lemma layerPlusEmb_layerPlusQuotEquivCycProd_symm (b : ℕ)
    (a : letI : NeZero (ℓ ^ b) := neZero_prime_pow b
         (New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b)).range) (s : ℤˣ) :
    letI : NeZero (ℓ ^ b) := neZero_prime_pow b
    layerPlusEmb ℓ E b ((layerPlusQuotEquivCycProd (ℓ := ℓ) (E := E) b).symm (a, s)) =
      (if s = 1 then a.1 else -a.1, s) := by
  let : NeZero (ℓ ^ b) := neZero_prime_pow b
  rw [← layerPlusQuotEquivLabel_val]
  simp only [layerPlusQuotEquivCycProd, MulEquiv.symm_trans_apply, MulEquiv.apply_symm_apply]
  exact layerLabelSubgroupEquivCycProd_symm_val b a s

/-- **Canonical minus-group-ring isomorphism on the cyclotomic layer `H_b` (ALL primes `ℓ`, incl. `ℓ = 2`,
over EVERY `CommRing O`, incl. `ℤ`, `ℤ_[ℓ]`, `ℤ_[2]`!):**
`minusGroupRing O (H_b ≃ₐ[E⁺] H_b) (layerAction b 1 true) ≃ₐ[O] MonoidAlgebra O (cyc).range`. -/
def minusGroupRingLayerEquivCyc (O : Type) [CommRing O] (b : ℕ) :
    letI : NeZero (ℓ ^ b) := neZero_prime_pow b
    minusGroupRing O (H_b(b) ≃ₐ[baseF] H_b(b))
        (New.OddPart.RitterWeiss.Tate.layerAction (ℓ := ℓ) b (1 : Gal(New.Ω / E)) true) ≃ₐ[O]
      MonoidAlgebra O (New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b)).range := by
  letI : NeZero (ℓ ^ b) := neZero_prime_pow b
  let e1 := minusGroupRingCongr O (layerAutEquivCycProd (ℓ := ℓ) (E := E) b)
    (New.OddPart.RitterWeiss.Tate.layerAction (ℓ := ℓ) b (1 : Gal(New.Ω / E)) true)
  have hc : layerAutEquivCycProd (ℓ := ℓ) (E := E) b
      (New.OddPart.RitterWeiss.Tate.layerAction (ℓ := ℓ) b (1 : Gal(New.Ω / E)) true) = (1, -1) :=
    layerAutEquivCycProd_conj b
  let e2 : minusGroupRing O _ (layerAutEquivCycProd (ℓ := ℓ) (E := E) b
      (New.OddPart.RitterWeiss.Tate.layerAction (ℓ := ℓ) b (1 : Gal(New.Ω / E)) true)) ≃ₐ[O]
      minusGroupRing O _ ((1, -1) : (New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b)).range × ℤˣ) :=
    AlgEquiv.ofRingEquiv (f := Ideal.quotEquivOfEq (by rw [hc])) fun r ↦ rfl
  exact (e1.trans e2).trans (minusGroupRingProdUnitsIntEquiv O _)

/-- **Exact image of `RitterWeissLayerGroup`'s `inverseClassTheta` in `O[(cyc).range]`:**
under `ℤ[G] → minusGroupRing O G c ≃ₐ[O] O[(cyc).range]`,
`∑ s : G, θ ((layerLabelEquiv b s).1)⁻¹ • of s` maps to
`groupRingInvolution O (cyc).range (stickelbergerElemSharpR (fun a ↦ ((θ (a.1, 1) - θ (-a.1, -1) : ℤ) : O)))`
— matching `RibetLayerGenerator.LayerRibetDatum.thetaSharp` verbatim! -/
theorem minusGroupRingLayerEquivCyc_sum_inv (O : Type) [CommRing O] (b : ℕ)
    (θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ) :
    letI : NeZero (ℓ ^ b) := neZero_prime_pow b
    letI : Algebra ℤ[H_b(b) ≃ₐ[baseF] H_b(b)]
      (minusGroupRing O (H_b(b) ≃ₐ[baseF] H_b(b))
        (New.OddPart.RitterWeiss.Tate.layerAction (ℓ := ℓ) b (1 : Gal(New.Ω / E)) true)) :=
      New.OddPart.RitterWeiss.Tate.minusScalarAlgebra O _
    let _ : Fintype (New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b)).range :=
      Fintype.ofFinite _
    minusGroupRingLayerEquivCyc (ℓ := ℓ) (E := E) O b
      (algebraMap ℤ[H_b(b) ≃ₐ[baseF] H_b(b)] _
        (∑ s : H_b(b) ≃ₐ[baseF] H_b(b),
          θ ((New.OddPart.RitterWeiss.Tate.layerLabelEquiv (ℓ := ℓ) b s).1)⁻¹ •
            MonoidAlgebra.of ℤ (H_b(b) ≃ₐ[baseF] H_b(b)) s)) =
    New.OddPart.groupRingInvolution O
      (New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b)).range
      (New.OddPart.stickelbergerElemSharpR fun a ↦ ((θ (a.1, 1) - θ (-a.1, -1) : ℤ) : O)) := by
  let : NeZero (ℓ ^ b) := neZero_prime_pow b
  let : Algebra ℤ[H_b(b) ≃ₐ[baseF] H_b(b)]
    (minusGroupRing O (H_b(b) ≃ₐ[baseF] H_b(b))
      (New.OddPart.RitterWeiss.Tate.layerAction (ℓ := ℓ) b (1 : Gal(New.Ω / E)) true)) :=
    New.OddPart.RitterWeiss.Tate.minusScalarAlgebra O _
  intro hFintypeCyc
  let cyc := New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b)
  let G := H_b(b) ≃ₐ[baseF] H_b(b)
  let c := New.OddPart.RitterWeiss.Tate.layerAction (ℓ := ℓ) b (1 : Gal(New.Ω / E)) true
  rw [map_sum, map_sum]
  have hterm (s : G) :
      minusGroupRingLayerEquivCyc (ℓ := ℓ) (E := E) O b
        (algebraMap ℤ[G] (minusGroupRing O G c)
          (θ ((New.OddPart.RitterWeiss.Tate.layerLabelEquiv (ℓ := ℓ) b s).1)⁻¹ •
            MonoidAlgebra.of ℤ G s)) =
      MonoidAlgebra.single (layerAutEquivCycProd (ℓ := ℓ) (E := E) b s).1
        ((((layerAutEquivCycProd (ℓ := ℓ) (E := E) b s).2 : ℤ) : O) *
          (θ ((New.OddPart.RitterWeiss.Tate.layerLabelEquiv (ℓ := ℓ) b s).1)⁻¹ : O)) := by
    have hsmul : θ ((New.OddPart.RitterWeiss.Tate.layerLabelEquiv (ℓ := ℓ) b s).1)⁻¹ •
        MonoidAlgebra.of ℤ G s =
        MonoidAlgebra.single s (θ ((New.OddPart.RitterWeiss.Tate.layerLabelEquiv (ℓ := ℓ) b s).1)⁻¹) := by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, zsmul_eq_mul, mul_one, Int.cast_id]
    rw [hsmul]
    have hmap_single : algebraMap ℤ[G] (minusGroupRing O G c)
        (MonoidAlgebra.single s (θ ((New.OddPart.RitterWeiss.Tate.layerLabelEquiv (ℓ := ℓ) b s).1)⁻¹)) =
        Ideal.Quotient.mk _ (MonoidAlgebra.single s
          ((θ ((New.OddPart.RitterWeiss.Tate.layerLabelEquiv (ℓ := ℓ) b s).1)⁻¹ : ℤ) : O)) := by
      change Ideal.Quotient.mk _ (MonoidAlgebra.mapAlgHom G (Algebra.ofId ℤ O)
        (MonoidAlgebra.single s _)) = _
      rw [MonoidAlgebra.mapAlgHom_single]
      rfl
    rw [hmap_single]
    unfold minusGroupRingLayerEquivCyc
    simp only [AlgEquiv.trans_apply]
    change minusGroupRingProdUnitsIntEquiv O cyc.range
      ((AlgEquiv.ofRingEquiv (f := Ideal.quotEquivOfEq _) _)
        (minusGroupRingCongr O (layerAutEquivCycProd (ℓ := ℓ) (E := E) b) c
          (Ideal.Quotient.mk _ (MonoidAlgebra.single s
            ((θ ((New.OddPart.RitterWeiss.Tate.layerLabelEquiv (ℓ := ℓ) b s).1)⁻¹ : ℤ) : O))))) = _
    rw [minusGroupRingCongr_mk_single]
    exact minusGroupRingProdUnitsIntEquiv_mk_single O cyc.range _ _ _
  rw [Finset.sum_congr rfl fun s _ ↦ hterm s]
  rw [Fintype.sum_equiv (layerAutEquivCycProd (ℓ := ℓ) (E := E) b).toEquiv _
    (fun p : cyc.range × ℤˣ ↦
      MonoidAlgebra.single p.1
        (((p.2 : ℤ) : O) *
          (θ ((layerLabelSubgroupEquivCycProd (ℓ := ℓ) (E := E) b).symm p).1⁻¹ : O))) fun s ↦ by
    congr 2
    have h1 : (layerLabelSubgroupEquivCycProd (ℓ := ℓ) (E := E) b).symm
        ((layerAutEquivCycProd (ℓ := ℓ) (E := E) b).toEquiv s) =
        New.OddPart.RitterWeiss.Tate.layerLabelEquiv (ℓ := ℓ) b s :=
      (layerLabelSubgroupEquivCycProd (ℓ := ℓ) (E := E) b).symm_apply_apply _
    rw [h1]]
  rw [Fintype.sum_prod_type]
  have hunits : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact Int.units_eq_one_or u
  have h1ne : (1 : ℤˣ) ≠ -1 := by decide
  have hnegne : (-1 : ℤˣ) ≠ 1 := by decide
  rw [← New.OddPart.groupRingInvolution_stickelbergerElemR,
    New.OddPart.groupRingInvolution_involutive]
  unfold New.OddPart.stickelbergerElemR
  refine Fintype.sum_equiv (Equiv.inv cyc.range) _ _ fun a ↦ ?_
  rw [hunits, Finset.sum_pair h1ne]
  rw [layerLabelSubgroupEquivCycProd_symm_val, layerLabelSubgroupEquivCycProd_symm_val]
  simp only [↓reduceIte, hnegne, Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg,
    neg_one_mul]
  rw [← MonoidAlgebra.single_add]
  congr 1
  have hinv1 : ((a.1, (1 : ℤˣ))⁻¹ : (ZMod (ℓ ^ b))ˣ × ℤˣ) = (a.1⁻¹, 1) := by ext <;> simp
  have hinv2 : ((-a.1, (-1 : ℤˣ))⁻¹ : (ZMod (ℓ ^ b))ˣ × ℤˣ) = (-a.1⁻¹, -1) := by
    refine Prod.ext (Units.ext ?_) (Units.ext ?_) <;> simp
  rw [hinv1, hinv2]
  change (θ (a.1⁻¹, 1) : O) + -(θ (-a.1⁻¹, -1) : O) = ((θ ((a⁻¹).1, 1) - θ (-(a⁻¹).1, -1) : ℤ) : O)
  rw [Int.cast_sub, sub_eq_add_neg]
  rfl

/-! ### Exact character-evaluation dictionary between odd characters of `Gal(H_b / E⁺)` and all characters of `(cyc).range` -/

/-- The unique order-2 element `ofAdd (1 / 2)` of `Multiplicative New.QZ`. -/
private def qzHalf : Multiplicative New.QZ :=
  Multiplicative.ofAdd (QuotientAddGroup.mk (1 / 2 : ℚ))

private lemma qzHalf_mul_self : qzHalf * qzHalf = 1 := by
  change Multiplicative.ofAdd
    (QuotientAddGroup.mk (s := AddSubgroup.zmultiples (1 : ℚ)) (1 / 2 : ℚ) +
     QuotientAddGroup.mk (s := AddSubgroup.zmultiples (1 : ℚ)) (1 / 2 : ℚ)) =
    Multiplicative.ofAdd 0
  congr 1
  rw [← QuotientAddGroup.mk_add]
  have h1 : (1 / 2 : ℚ) + (1 / 2 : ℚ) = ((1 : ℤ) : ℚ) := by norm_num
  rw [h1]
  exact (QuotientAddGroup.eq_zero_iff _).2 ⟨1, by simp⟩

private lemma qzHalf_ne_one : qzHalf ≠ 1 := by
  intro h
  have h0 : (QuotientAddGroup.mk (1 / 2 : ℚ) : New.QZ) = 0 := Multiplicative.ofAdd.injective h
  obtain ⟨k, hk⟩ := (QuotientAddGroup.eq_zero_iff _).1 h0
  have h2 : (2 : ℚ) * (k : ℚ) = 1 := by
    have hk' : (k : ℚ) = 1 / 2 := by simpa [zsmul_eq_mul] using hk
    linarith
  have h2z : (2 : ℤ) * k = 1 := by exact_mod_cast h2
  omega

private lemma qzToComplex_qzHalf : (New.qzToComplex qzHalf : ℂ) = -1 := by
  have hsq : ((New.qzToComplex qzHalf : ℂ)) ^ 2 = 1 := by
    rw [sq, ← Units.val_mul, ← map_mul, qzHalf_mul_self, map_one, Units.val_one]
  have hne : (New.qzToComplex qzHalf : ℂ) ≠ 1 := by
    intro h1
    have hu : New.qzToComplex qzHalf = 1 := Units.ext h1
    exact qzHalf_ne_one (New.qzToComplex_injective (by simpa using hu))
  exact (sq_eq_one_iff.1 hsq).resolve_left hne

/-- Sign character `ℤˣ →* Multiplicative New.QZ` sending `1 ↦ 1` and `-1 ↦ qzHalf`. -/
private def unitsIntToQZ : ℤˣ →* Multiplicative New.QZ where
  toFun s := if s = 1 then 1 else qzHalf
  map_one' := by simp
  map_mul' s t := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl
    · simp
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp [hne]
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp [hne]
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp [hne, qzHalf_mul_self]

/-- **Bijection between odd characters of `Gal(H_b / E⁺)` and ALL characters of `(cyc).range`:**
valid for EVERY prime `ℓ` (including `ℓ = 2`) and EVERY layer `b : ℕ`. -/
def oddCharEquivCycChar (b : ℕ) :
    letI : NeZero (ℓ ^ b) := neZero_prime_pow b
    {ψ : (Gal(New.Ω / baseF) ⧸ (layerPlusSubgroup ℓ E b).toSubgroup) →* Multiplicative New.QZ //
      ψ (layerPlusConj ℓ E b) ≠ 1} ≃
      ((New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b)).range →* Multiplicative New.QZ) := by
  letI : NeZero (ℓ ^ b) := neZero_prime_pow b
  let cyc := New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b)
  let e := layerPlusQuotEquivCycProd (ℓ := ℓ) (E := E) b
  refine
    { toFun := fun ⟨ψ, _⟩ ↦
        (ψ.comp e.symm.toMonoidHom).comp (MonoidHom.inl cyc.range ℤˣ)
      invFun := fun χ ↦
        ⟨(χ.comp (MonoidHom.fst cyc.range ℤˣ) * unitsIntToQZ.comp (MonoidHom.snd cyc.range ℤˣ)).comp
            e.toMonoidHom, by
          change χ (e (layerPlusConj ℓ E b)).1 * unitsIntToQZ (e (layerPlusConj ℓ E b)).2 ≠ 1
          rw [layerPlusQuotEquivCycProd_conj]
          have hne : (-1 : ℤˣ) ≠ 1 := by decide
          simp [unitsIntToQZ, hne, qzHalf_ne_one]⟩
      left_inv := fun ⟨ψ, hψ⟩ ↦ Subtype.ext (MonoidHom.ext fun g ↦ by
        have hψc : ψ (layerPlusConj ℓ E b) = qzHalf := by
          have hsq : ψ (layerPlusConj ℓ E b) * ψ (layerPlusConj ℓ E b) = 1 := by
            rw [← map_mul, layerPlusConj_mul_self, map_one]
          have h2 : (New.qzToComplex (ψ (layerPlusConj ℓ E b)) : ℂ) ^ 2 = 1 := by
            rw [sq, ← Units.val_mul, ← map_mul, hsq, map_one, Units.val_one]
          have hne : (New.qzToComplex (ψ (layerPlusConj ℓ E b)) : ℂ) ≠ 1 := fun h1 ↦
            hψ (New.qzToComplex_injective (by simpa using Units.ext h1))
          have hneg : (New.qzToComplex (ψ (layerPlusConj ℓ E b)) : ℂ) = -1 :=
            (sq_eq_one_iff.1 h2).resolve_left hne
          exact New.qzToComplex_injective (Units.ext (hneg.trans qzToComplex_qzHalf.symm))
        change ψ (e.symm ((e g).1, 1)) * unitsIntToQZ (e g).2 = ψ g
        rcases Int.units_eq_one_or (e g).2 with h1 | hneg
        · simp only [h1, map_one, mul_one]
          congr 1
          apply e.injective
          rw [e.apply_symm_apply]
          exact Prod.ext rfl h1.symm
        · have hne : (-1 : ℤˣ) ≠ 1 := by decide
          simp only [hneg, unitsIntToQZ, MonoidHom.coe_mk, OneHom.coe_mk, hne, ↓reduceIte, ← hψc,
            ← map_mul]
          congr 1
          apply e.injective
          rw [map_mul, e.apply_symm_apply, layerPlusQuotEquivCycProd_conj]
          exact Prod.ext (by simp) (by simpa using hneg.symm))
      right_inv := fun χ ↦ MonoidHom.ext fun a ↦ by
        change (χ (e (e.symm (a, 1))).1 * unitsIntToQZ (e (e.symm (a, 1))).2) = χ a
        rw [e.apply_symm_apply]
        simp [unitsIntToQZ] }

/-- **Exact character-evaluation identity between `O[(cyc).range]` and `Gal(H_b / E⁺)`:**
for every `θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ` and every odd character `ψ` of `Gal(H_b / E⁺)`:
`∑ a : (cyc).range, qzToComplex (ψ_E a) * (θ (a, 1) - θ (-a, -1)) = ∑ g : Gal(H_b / E⁺), qzToComplex (ψ g) * θ (layerPlusEmb g)`. -/
theorem sum_qzToComplex_cyc_signed_eq_layerPlus (b : ℕ)
    (θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ)
    (ψ : (Gal(New.Ω / baseF) ⧸ (layerPlusSubgroup ℓ E b).toSubgroup) →* Multiplicative New.QZ)
    (hψ : ψ (layerPlusConj ℓ E b) ≠ 1) :
    letI : NeZero (ℓ ^ b) := neZero_prime_pow b
    let _ : Finite (Gal(New.Ω / baseF) ⧸ (layerPlusSubgroup ℓ E b).toSubgroup) :=
      (layerPlusSubgroup ℓ E b).toSubgroup.quotient_finite_of_isOpen (layerPlusSubgroup ℓ E b).isOpen'
    let _ : Fintype (Gal(New.Ω / baseF) ⧸ (layerPlusSubgroup ℓ E b).toSubgroup) := Fintype.ofFinite _
    let _ : Fintype (New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b)).range :=
      Fintype.ofFinite _
    (∑ a : (New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b)).range,
        (New.qzToComplex (oddCharEquivCycChar (ℓ := ℓ) (E := E) b ⟨ψ, hψ⟩ a) : ℂ) *
          ((θ (a.1, 1) - θ (-a.1, -1) : ℤ) : ℂ)) =
      ∑ g : Gal(New.Ω / baseF) ⧸ (layerPlusSubgroup ℓ E b).toSubgroup,
        (New.qzToComplex (ψ g) : ℂ) * (θ (layerPlusEmb ℓ E b g) : ℂ) := by
  let : NeZero (ℓ ^ b) := neZero_prime_pow b
  intro hFinG hFintypeG hFintypeCyc
  let cyc := New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b)
  let e := layerPlusQuotEquivCycProd (ℓ := ℓ) (E := E) b
  have hψc : (New.qzToComplex (ψ (layerPlusConj ℓ E b)) : ℂ) = -1 := by
    have hsq : ψ (layerPlusConj ℓ E b) * ψ (layerPlusConj ℓ E b) = 1 := by
      rw [← map_mul, layerPlusConj_mul_self, map_one]
    have h2 : (New.qzToComplex (ψ (layerPlusConj ℓ E b)) : ℂ) ^ 2 = 1 := by
      rw [sq, ← Units.val_mul, ← map_mul, hsq, map_one, Units.val_one]
    have hne : (New.qzToComplex (ψ (layerPlusConj ℓ E b)) : ℂ) ≠ 1 := fun h1 ↦
      hψ (New.qzToComplex_injective (by simpa using Units.ext h1))
    exact (sq_eq_one_iff.1 h2).resolve_left hne
  conv_rhs =>
    rw [Fintype.sum_equiv e.toEquiv _ (fun p : cyc.range × ℤˣ ↦
      (New.qzToComplex (ψ (e.symm p)) : ℂ) * (θ (layerPlusEmb ℓ E b (e.symm p)) : ℂ)) fun g ↦ by
        simp]
  rw [Fintype.sum_prod_type]
  have hunits : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact Int.units_eq_one_or u
  have h1ne : (1 : ℤˣ) ≠ -1 := by decide
  have hnegne : (-1 : ℤˣ) ≠ 1 := by decide
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hunits, Finset.sum_pair h1ne,
    layerPlusEmb_layerPlusQuotEquivCycProd_symm, layerPlusEmb_layerPlusQuotEquivCycProd_symm]
  simp only [↓reduceIte, hnegne]
  have hneg_elem : e.symm (a, -1) = e.symm (a, 1) * layerPlusConj ℓ E b := by
    apply e.injective
    rw [map_mul, e.apply_symm_apply, e.apply_symm_apply, layerPlusQuotEquivCycProd_conj]
    simp
  rw [hneg_elem, map_mul, map_mul, Units.val_mul, hψc]
  change (New.qzToComplex (ψ (e.symm (a, 1))) : ℂ) * ((θ (a.1, 1) - θ (-a.1, -1) : ℤ) : ℂ) = _
  push_cast
  ring

end UnifiedLayerGalois

section DyadicThetaBridge

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]

local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
local instance (b : ℕ) : Algebra (maximalRealSubfield E) (New.OddPart.layerField 2 E b) :=
  New.OddPart.RitterWeiss.Tate.layerBaseAlgebra b
local instance (b : ℕ) : CommGroup (New.OddPart.layerField 2 E b ≃ₐ[maximalRealSubfield E]
    New.OddPart.layerField 2 E b) := layerAutCommGroup 2 E b

/-- **Exact image of `RitterWeissLayerGroup`'s `inverseClassTheta` at `ℓ = 2`:**
under `ℤ[G₂] → minusGroupRing O G₂ c ≃ₐ[O] O[(cyc).range]`, `inverseClassTheta b θ` maps to
`groupRingInvolution O (cyc).range (stickelbergerElemSharpR (fun a ↦ ((θ (a.1, 1) - θ (-a.1, -1) : ℤ) : O)))`! -/
theorem minusGroupRingLayerEquivCyc_inverseClassTheta_two (O : Type) [CommRing O] (b : ℕ)
    (θ : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ) :
    letI : NeZero (2 ^ b) := ⟨pow_ne_zero b Nat.prime_two.ne_zero⟩
    letI : Algebra ℤ[New.OddPart.layerField 2 E b ≃ₐ[maximalRealSubfield E] New.OddPart.layerField 2 E b]
      (minusGroupRing O (New.OddPart.layerField 2 E b ≃ₐ[maximalRealSubfield E] New.OddPart.layerField 2 E b)
        (New.OddPart.RitterWeiss.Tate.layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true)) :=
      New.OddPart.RitterWeiss.Tate.minusScalarAlgebra O _
    let _ : Fintype (New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (2 ^ b)).range :=
      Fintype.ofFinite _
    minusGroupRingLayerEquivCyc (ℓ := 2) (E := E) O b
      (algebraMap ℤ[New.OddPart.layerField 2 E b ≃ₐ[maximalRealSubfield E] New.OddPart.layerField 2 E b] _
        (New.OddPart.RitterWeiss.Tate.inverseClassTheta (E := E) b θ)) =
    New.OddPart.groupRingInvolution O
      (New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (2 ^ b)).range
      (New.OddPart.stickelbergerElemSharpR fun a ↦ ((θ (a.1, 1) - θ (-a.1, -1) : ℤ) : O)) := by
  let : NeZero (2 ^ b) := ⟨pow_ne_zero b Nat.prime_two.ne_zero⟩
  rw [New.OddPart.RitterWeiss.Tate.inverseClassTheta_eq_sum_galois b θ]
  exact minusGroupRingLayerEquivCyc_sum_inv (ℓ := 2) (E := E) O b θ

end DyadicThetaBridge

/-! ## Part 4: Group-ring norm ↔ character product, `ℤ_[ℓ]`-length, & `RibetIndexComparison` producers -/

section GroupRingNormAndLength

/-- Basis `g ↦ MonoidAlgebra.single g 1` of `MonoidAlgebra R G` over any commutative ring `R`
for finite `G`. -/
def monoidAlgebraBasis (R G : Type*) [CommRing R] [Monoid G] [Fintype G] :
    Module.Basis G R (MonoidAlgebra R G) :=
  Module.Basis.ofEquivFun
    { toFun := fun x g ↦ x.coeff g
      invFun := fun f ↦ ∑ g : G, MonoidAlgebra.single g (f g)
      left_inv := fun x ↦ by
        ext g
        rw [MonoidAlgebra.coeff_sum]
        change (Finsupp.applyAddHom g) _ = x.coeff g
        rw [map_sum, Finset.sum_eq_single g]
        · simp [MonoidAlgebra.coeff_single]
        · intro k _ hkg
          change (MonoidAlgebra.single k (x.coeff k)).coeff g = 0
          rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hkg.symm]
        · intro h; exact absurd (Finset.mem_univ g) h
      right_inv := fun f ↦ funext fun g ↦ by
        dsimp only
        rw [MonoidAlgebra.coeff_sum]
        change (Finsupp.applyAddHom g) _ = f g
        rw [map_sum, Finset.sum_eq_single g]
        · simp [MonoidAlgebra.coeff_single]
        · intro k _ hkg
          change (MonoidAlgebra.single k (f k)).coeff g = 0
          rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hkg.symm]
        · intro h; exact absurd (Finset.mem_univ g) h
      map_add' := fun x y ↦ funext fun g ↦ by simp [MonoidAlgebra.coeff_add]
      map_smul' := fun r x ↦ funext fun g ↦ by simp [MonoidAlgebra.coeff_smul] }

lemma monoidAlgebraBasis_apply (R G : Type*) [CommRing R] [Monoid G] [Fintype G] (g : G) :
    monoidAlgebraBasis R G g = MonoidAlgebra.single g (1 : R) := by
  apply (monoidAlgebraBasis R G).repr.injective
  ext k
  rw [Module.Basis.repr_self]
  change Finsupp.single g (1 : R) k = (MonoidAlgebra.single g (1 : R)).coeff k
  rw [MonoidAlgebra.coeff_single]

lemma monoidAlgebraBasis_repr_apply (R G : Type*) [CommRing R] [Monoid G] [Fintype G]
    (x : MonoidAlgebra R G) (g : G) :
    (monoidAlgebraBasis R G).repr x g = x.coeff g := rfl

private lemma coeff_mul_single_one {R G : Type*} [CommRing R] [CommGroup G] [Fintype G]
    (y : MonoidAlgebra R G) (g h : G) :
    (y * MonoidAlgebra.single g (1 : R)).coeff h = y.coeff (h * g⁻¹) := by
  have hy : y = ∑ k : G, MonoidAlgebra.single k (y.coeff k) := by
    ext k
    rw [MonoidAlgebra.coeff_sum]
    change y.coeff k = (Finsupp.applyAddHom k) (∑ j : G, (MonoidAlgebra.single j (y.coeff j)).coeff)
    rw [map_sum, Finset.sum_eq_single k]
    · simp [MonoidAlgebra.coeff_single]
    · intro j _ hjk
      change (MonoidAlgebra.single j (y.coeff j)).coeff k = 0
      rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hjk.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  conv_lhs => rw [hy]
  rw [Finset.sum_mul, MonoidAlgebra.coeff_sum]
  change (Finsupp.applyAddHom h)
    (∑ k : G, (MonoidAlgebra.single k (y.coeff k) * MonoidAlgebra.single g (1 : R)).coeff) = _
  rw [map_sum, Finset.sum_eq_single (h * g⁻¹)]
  · rw [MonoidAlgebra.single_mul_single, mul_one, _root_.inv_mul_cancel_right]
    change (MonoidAlgebra.single h (y.coeff (h * g⁻¹))).coeff h = _
    simp [MonoidAlgebra.coeff_single]
  · intro k _ hkne
    rw [MonoidAlgebra.single_mul_single, mul_one]
    change (MonoidAlgebra.single (k * g) (y.coeff k)).coeff h = 0
    rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne]
    intro heq
    exact hkne (by rw [heq, _root_.mul_inv_cancel_right])
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Base-change invariance of `Algebra.norm` on finite group rings:
`Algebra.norm O (map x) = ((Algebra.norm ℤ x : ℤ) : O)` for every commutative ring `O`. -/
theorem algebraNorm_monoidAlgebra_map_int (O : Type*) [CommRing O] {G : Type*} [CommGroup G]
    [Fintype G] (x : MonoidAlgebra ℤ G) :
    Algebra.norm O (MonoidAlgebra.mapAlgHom G (Algebra.ofId ℤ O) x) =
      ((Algebra.norm ℤ x : ℤ) : O) := by
  let bZ := monoidAlgebraBasis ℤ G
  let bO := monoidAlgebraBasis O G
  rw [Algebra.norm_eq_matrix_det bZ, Algebra.norm_eq_matrix_det bO]
  have hmat : Algebra.leftMulMatrix bO (MonoidAlgebra.mapAlgHom G (Algebra.ofId ℤ O) x) =
      (Int.castRingHom O).mapMatrix (Algebra.leftMulMatrix bZ x) := by
    ext h g
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
      Algebra.leftMulMatrix_eq_repr_mul, monoidAlgebraBasis_repr_apply, monoidAlgebraBasis_repr_apply,
      monoidAlgebraBasis_apply, monoidAlgebraBasis_apply, coeff_mul_single_one, coeff_mul_single_one]
    change (MonoidAlgebra.mapAlgHom G (Algebra.ofId ℤ O) x).coeff (h * g⁻¹) =
      ((x.coeff (h * g⁻¹) : ℤ) : O)
    simp
  rw [hmat, ← RingHom.map_det]
  rfl

/-- **Group-ring norm as character product over `ℂ`:**
for any finite commutative group `G` and any `x : MonoidAlgebra ℤ G`,
`((Algebra.norm ℤ x : ℤ) : ℂ) = ∏ ψ : G →* Multiplicative QZ, ∑ g : G, qzToComplex (ψ g) * x.coeff g`. -/
theorem algebraNorm_monoidAlgebra_int_eq_prod_chars {G : Type*} [CommGroup G] [Fintype G]
    (x : MonoidAlgebra ℤ G) :
    let _ : Fintype (G →* Multiplicative New.QZ) := Fintype.ofFinite _
    ((Algebra.norm ℤ x : ℤ) : ℂ) =
      ∏ ψ : G →* Multiplicative New.QZ,
        ∑ g : G, (New.qzToComplex (ψ g) : ℂ) * (x.coeff g : ℂ) := by
  intro hFintypeDual
  rw [← algebraNorm_monoidAlgebra_map_int ℂ x]
  let y : MonoidAlgebra ℂ G := MonoidAlgebra.mapAlgHom G (Algebra.ofId ℤ ℂ) x
  -- Construct the `ℂ`-algebra isomorphism `eChar : MonoidAlgebra ℂ G ≃ₐ[ℂ] ((G →* Multiplicative QZ) → ℂ)`.
  let fChar : MonoidAlgebra ℂ G →ₐ[ℂ] ((G →* Multiplicative New.QZ) → ℂ) :=
    MonoidAlgebra.lift ℂ ((G →* Multiplicative New.QZ) → ℂ) G
      { toFun := fun g ψ ↦ (New.qzToComplex (ψ g) : ℂ)
        map_one' := by ext ψ; simp
        map_mul' := fun g₁ g₂ ↦ by ext ψ; simp [map_mul] }
  have hfChar_single (g : G) (r : ℂ) (ψ : G →* Multiplicative New.QZ) :
      fChar (MonoidAlgebra.single g r) ψ = r * (New.qzToComplex (ψ g) : ℂ) := by
    simp [fChar, MonoidAlgebra.lift_single]
  have hfChar_apply (z : MonoidAlgebra ℂ G) (ψ : G →* Multiplicative New.QZ) :
      fChar z ψ = ∑ g : G, (New.qzToComplex (ψ g) : ℂ) * z.coeff g := by
    have hz : z = ∑ g : G, MonoidAlgebra.single g (z.coeff g) := by
      ext k
      rw [MonoidAlgebra.coeff_sum]
      change z.coeff k = (Finsupp.applyAddHom k) (∑ j : G, (MonoidAlgebra.single j (z.coeff j)).coeff)
      rw [map_sum, Finset.sum_eq_single k]
      · simp [MonoidAlgebra.coeff_single]
      · intro j _ hjk
        change (MonoidAlgebra.single j (z.coeff j)).coeff k = 0
        rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hjk.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    conv_lhs => rw [hz]
    rw [map_sum]
    change (∑ g : G, fChar (MonoidAlgebra.single g (z.coeff g))) ψ = _
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [hfChar_single, mul_comm]
  -- Surjectivity of `fChar` via character orthogonality.
  have hfChar_surj : Function.Surjective fChar := by
    intro F
    have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    let orth (ψ₀ : G →* Multiplicative New.QZ) : MonoidAlgebra ℂ G :=
      ∑ g : G, MonoidAlgebra.single g (((New.qzToComplex (ψ₀ g))⁻¹ : ℂˣ) : ℂ)
    have horth (ψ₀ ψ : G →* Multiplicative New.QZ) :
        fChar (orth ψ₀) ψ = if ψ = ψ₀ then (Fintype.card G : ℂ) else 0 := by
      unfold orth
      rw [map_sum, Finset.sum_apply]
      have hterm (g : G) : fChar (MonoidAlgebra.single g (((New.qzToComplex (ψ₀ g))⁻¹ : ℂˣ) : ℂ)) ψ =
          ((New.qzToComplex ((ψ₀⁻¹ * ψ) g) : ℂˣ) : ℂ) := by
        rw [hfChar_single]
        rw [← Units.val_mul, MonoidHom.mul_apply, MonoidHom.inv_apply, map_mul, map_inv]
      simp_rw [hterm]
      by_cases h : ψ = ψ₀
      · subst h
        rw [ite_eq_left rfl]
        simp
      · rw [ite_eq_right h]
        have hne : ψ₀⁻¹ * ψ ≠ 1 := fun h1 ↦ h (inv_mul_eq_one.1 h1).symm
        obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G, (ψ₀⁻¹ * ψ) g₀ ≠ 1 := by
          by_contra hall; push Not at hall; exact hne (MonoidHom.ext hall)
        set S : ℂ := ∑ g : G, (New.qzToComplex ((ψ₀⁻¹ * ψ) g) : ℂ)
        set u : ℂ := (New.qzToComplex ((ψ₀⁻¹ * ψ) g₀) : ℂ)
        have hu_ne : u - 1 ≠ 0 := by
          rw [sub_ne_zero]
          intro hu1
          have hu1' : New.qzToComplex ((ψ₀⁻¹ * ψ) g₀) = 1 :=
            Units.ext (show ((New.qzToComplex ((ψ₀⁻¹ * ψ) g₀) : ℂˣ) : ℂ) = (1 : ℂˣ) from hu1)
          exact hg₀ (New.qzToComplex_injective (by simpa using hu1'))
        have hmul : u * S = S := by
          rw [Finset.mul_sum]
          refine Fintype.sum_equiv (Equiv.mulLeft g₀) _ _ fun g ↦ ?_
          change u * (New.qzToComplex ((ψ₀⁻¹ * ψ) g) : ℂ) =
            (New.qzToComplex ((ψ₀⁻¹ * ψ) (g₀ * g)) : ℂ)
          rw [map_mul, map_mul, Units.val_mul]
        exact (mul_eq_zero.1 (show (u - 1) * S = 0 by rw [sub_mul, one_mul, hmul, sub_self])).resolve_left hu_ne
    refine ⟨∑ ψ₀ : G →* Multiplicative New.QZ, ((Fintype.card G : ℂ)⁻¹ * F ψ₀) • orth ψ₀, ?_⟩
    ext ψ
    rw [map_sum]
    change (∑ ψ₀ : G →* Multiplicative New.QZ,
      fChar (((Fintype.card G : ℂ)⁻¹ * F ψ₀) • orth ψ₀)) ψ = F ψ
    rw [Finset.sum_apply, Finset.sum_eq_single ψ]
    · rw [map_smul, Pi.smul_apply, _root_.smul_eq_mul, horth, ite_eq_left rfl]
      field_simp [hcard_ne]
    · intro ψ₀ _ hne
      rw [map_smul, Pi.smul_apply, _root_.smul_eq_mul, horth, ite_eq_right hne.symm, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ ψ) hmem
  -- Equal finite `ℂ`-dimension gives bijectivity of `fChar`!
  have hfin_eq : Module.finrank ℂ (MonoidAlgebra ℂ G) =
      Module.finrank ℂ ((G →* Multiplicative New.QZ) → ℂ) := by
    rw [Module.finrank_eq_card_basis (monoidAlgebraBasis ℂ G), Module.finrank_pi]
    exact (New.card_hom_mulQZ G).symm
  have hfChar_bij : Function.Bijective fChar :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq (f := fChar.toLinearMap)).2
      hfChar_surj, hfChar_surj⟩
  let eChar : MonoidAlgebra ℂ G ≃ₐ[ℂ] ((G →* Multiplicative New.QZ) → ℂ) :=
    AlgEquiv.ofBijective fChar hfChar_bij
  -- Transport `Algebra.norm ℂ y` along `eChar` to `((G →* Multiplicative QZ) → ℂ)`.
  have hnorm_congr : Algebra.norm ℂ y = Algebra.norm ℂ (eChar y) := by
    rw [Algebra.norm_apply, Algebra.norm_apply]
    have hconj : Algebra.lmul ℂ ((G →* Multiplicative New.QZ) → ℂ) (eChar y) =
        eChar.toLinearEquiv.toLinearMap ∘ₗ Algebra.lmul ℂ (MonoidAlgebra ℂ G) y ∘ₗ
          eChar.toLinearEquiv.symm.toLinearMap := by
      apply LinearMap.ext; intro f; funext ψ
      change eChar y ψ * f ψ = eChar (y * eChar.symm f) ψ
      rw [map_mul, eChar.apply_symm_apply]; rfl
    rw [hconj, LinearMap.det_conj]
  rw [hnorm_congr]
  -- On `ι → ℂ`, `Algebra.norm ℂ F = ∏ ψ, F ψ`.
  have hnorm_pi (F : (G →* Multiplicative New.QZ) → ℂ) : Algebra.norm ℂ F = ∏ ψ, F ψ := by
    rw [Algebra.norm_eq_matrix_det (Pi.basisFun ℂ (G →* Multiplicative New.QZ))]
    have hdiag : Algebra.leftMulMatrix (Pi.basisFun ℂ (G →* Multiplicative New.QZ)) F =
        Matrix.diagonal F := by
      ext ψ₁ ψ₂
      rw [Algebra.leftMulMatrix_eq_repr_mul, Pi.basisFun_repr, Pi.basisFun_apply, Pi.mul_apply,
        Matrix.diagonal_apply]
      by_cases h : ψ₁ = ψ₂
      · subst h; simp
      · simp [h]
    rw [hdiag, Matrix.det_diagonal]
  rw [hnorm_pi]
  refine Finset.prod_congr rfl fun ψ _ ↦ ?_
  change fChar y ψ = _
  rw [hfChar_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp [y]

private lemma isUnit_natCast_padicInt_of_not_dvd (ℓ : ℕ) [New.ThePrime ℓ] {m : ℕ} (hm : ¬ ℓ ∣ m) :
    IsUnit (m : ℤ_[ℓ]) := by
  have hℓ : ℓ.Prime := Fact.out
  have hmax : IsLocalRing.maximalIdeal ℤ_[ℓ] = Ideal.span {(ℓ : ℤ_[ℓ])} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer (ℓ : ℤ_[ℓ])).1 PadicInt.irreducible_p
  rw [← IsLocalRing.notMem_maximalIdeal, hmax]
  intro hmem
  have hker : (m : ℤ_[ℓ]) ∈ RingHom.ker (PadicInt.toZModPow 1 : ℤ_[ℓ] →+* ZMod (ℓ ^ 1)) := by
    rw [PadicInt.ker_toZModPow 1, pow_one]; exact hmem
  rw [RingHom.mem_ker, map_natCast, ZMod.natCast_eq_zero_iff, pow_one] at hker
  exact hm hker

/-- For every prime `ℓ` and nonzero `n : ℤ`, `addVal ℤ_[ℓ] (n : ℤ_[ℓ]) = n.natAbs.factorization ℓ`. -/
theorem addVal_padicInt_intCast (ℓ : ℕ) [New.ThePrime ℓ] {n : ℤ} (hn : n ≠ 0) :
    IsDiscreteValuationRing.addVal ℤ_[ℓ] (n : ℤ_[ℓ]) = (n.natAbs.factorization ℓ : ℕ∞) := by
  have hℓ : ℓ.Prime := Fact.out
  have hnat_ne : n.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hn
  let k := n.natAbs.factorization ℓ
  let m := n.natAbs / ℓ ^ k
  have hprod : ℓ ^ k * m = n.natAbs := Nat.ordProj_mul_ordCompl_eq_self n.natAbs ℓ
  have hm_cop : Nat.Coprime ℓ m := Nat.coprime_ordCompl hℓ hnat_ne
  have hm_ndvd : ¬ ℓ ∣ m := fun h ↦ by
    have h1 := Nat.dvd_gcd dvd_rfl h
    rw [hm_cop] at h1
    exact hℓ.not_dvd_one h1
  have hm_unit : IsUnit (m : ℤ_[ℓ]) := isUnit_natCast_padicInt_of_not_dvd ℓ hm_ndvd
  have hℓ_irred : Irreducible (ℓ : ℤ_[ℓ]) := PadicInt.irreducible_p
  have hℓ_val : IsDiscreteValuationRing.addVal ℤ_[ℓ] (ℓ : ℤ_[ℓ]) = 1 :=
    IsDiscreteValuationRing.addVal_uniformizer hℓ_irred
  have hn_eq : (n : ℤ_[ℓ]) = (if 0 ≤ n then (1 : ℤ_[ℓ]) else -1) * ((ℓ : ℤ_[ℓ]) ^ k * (m : ℤ_[ℓ])) := by
    have hcast : ((ℓ ^ k * m : ℕ) : ℤ_[ℓ]) = (ℓ : ℤ_[ℓ]) ^ k * (m : ℤ_[ℓ]) := by push_cast; rfl
    rw [← hcast, hprod]
    by_cases h0 : 0 ≤ n
    · rw [ite_eq_left h0, one_mul]
      exact congrArg Int.cast (Int.natAbs_of_nonneg h0).symm
    · rw [ite_eq_right h0, neg_one_mul]
      have hneg : n = -(n.natAbs : ℤ) := by omega
      have hneg' := congrArg (Int.cast (R := ℤ_[ℓ])) hneg
      simpa using hneg'
  have hsign_unit : IsUnit (if 0 ≤ n then (1 : ℤ_[ℓ]) else -1) := by
    split_ifs
    · exact isUnit_one
    · exact isUnit_one.neg
  rw [hn_eq, IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_mul,
    ← hsign_unit.unit_spec, IsDiscreteValuationRing.addVal_eq_zero_of_unit, zero_add,
    ← hm_unit.unit_spec, IsDiscreteValuationRing.addVal_eq_zero_of_unit, add_zero,
    IsDiscreteValuationRing.addVal_pow, hℓ_val, nsmul_eq_mul, mul_one]

/-- **DVR `ℤ_[ℓ]`-length of `ℤ_[ℓ][G] / (x)` for any integral group-ring element `x : ℤ[G]` with
nonzero norm:**
`Module.length ℤ_[ℓ] (ℤ_[ℓ][G] ⧸ Ideal.span {x}) = ((Algebra.norm ℤ x).natAbs.factorization ℓ : ℕ∞)`. -/
theorem length_quotient_span_monoidAlgebra_padicInt {ℓ : ℕ} [New.ThePrime ℓ]
    {G : Type} [CommGroup G] [Fintype G] (x : MonoidAlgebra ℤ G)
    (hx : Algebra.norm ℤ x ≠ 0) :
    Module.length ℤ_[ℓ] (MonoidAlgebra ℤ_[ℓ] G ⧸
      Ideal.span {MonoidAlgebra.mapAlgHom G (Algebra.ofId ℤ ℤ_[ℓ]) x}) =
      ((Algebra.norm ℤ x).natAbs.factorization ℓ : ℕ∞) := by
  let _ : New.DVR ℤ_[ℓ] := {}
  let _ : Module.Free ℤ_[ℓ] (MonoidAlgebra ℤ_[ℓ] G) := Module.Free.of_basis (monoidAlgebraBasis ℤ_[ℓ] G)
  let _ : Module.Finite ℤ_[ℓ] (MonoidAlgebra ℤ_[ℓ] G) := Module.Finite.of_basis (monoidAlgebraBasis ℤ_[ℓ] G)
  rw [New.length_quotient_span_singleton_eq_addVal_norm, algebraNorm_monoidAlgebra_map_int ℤ_[ℓ] x,
    addVal_padicInt_intCast ℓ hx]

/-- **Exact `ℤ_[ℓ]`-length of `ℤ_[ℓ] ⊗[ℤ] Q` for any finite abelian group `Q`:**
`Module.length ℤ_[ℓ] (ℤ_[ℓ] ⊗[ℤ] Q) = ((Nat.card Q).factorization ℓ : ℕ∞)`. -/
theorem length_padicInt_tensor_finite (ℓ : ℕ) [New.ThePrime ℓ]
    (Q : Type) [AddCommGroup Q] [Finite Q] :
    Module.length ℤ_[ℓ] (ℤ_[ℓ] ⊗[ℤ] Q) = ((Nat.card Q).factorization ℓ : ℕ∞) := by
  have hℓ : ℓ.Prime := Fact.out
  let k := (Nat.card Q).factorization ℓ
  let m := Nat.card Q / ℓ ^ k
  have hcard_pos : 0 < Nat.card Q := Nat.card_pos
  have hprod : ℓ ^ k * m = Nat.card Q := Nat.ordProj_mul_ordCompl_eq_self (Nat.card Q) ℓ
  have hm_cop : Nat.Coprime ℓ m := Nat.coprime_ordCompl hℓ hcard_pos.ne'
  have hm_unit : IsUnit (m : ℤ_[ℓ]) := isUnit_natCast_padicInt_of_not_dvd ℓ fun h ↦ by
    have h1 := Nat.dvd_gcd dvd_rfl h
    rw [hm_cop] at h1
    exact hℓ.not_dvd_one h1
  -- Primary subgroup `Q_ℓ = {q : Q | ℓ ^ k • q = 0}` has cardinality `ℓ ^ k`.
  let Q_ℓ : AddSubgroup Q :=
    { carrier := {q | ℓ ^ k • q = 0}
      zero_mem' := smul_zero _
      add_mem' := fun {a b} ha hb ↦ by change ℓ ^ k • (a + b) = 0; rw [smul_add, ha, hb, add_zero]
      neg_mem' := fun {a} ha ↦ by change ℓ ^ k • (-a) = 0; rw [smul_neg, ha, neg_zero] }
  have hQ_ℓ_card : Nat.card Q_ℓ = ℓ ^ k := by
    let eP : Q_ℓ ≃ pPrimarySubgroup (Multiplicative Q) ℓ :=
      { toFun := fun q ↦ ⟨Multiplicative.ofAdd q.1, ⟨k, by
          change Multiplicative.ofAdd (ℓ ^ k • q.1) = Multiplicative.ofAdd 0
          rw [q.2]⟩⟩
        invFun := fun x ↦ ⟨Multiplicative.toAdd x.1, by
          obtain ⟨n, hn⟩ := x.2
          have hord : addOrderOf (Multiplicative.toAdd x.1) ∣ ℓ ^ n :=
            addOrderOf_dvd_of_nsmul_eq_zero hn
          have hord_card : addOrderOf (Multiplicative.toAdd x.1) ∣ Nat.card Q := by
            have : Fintype Q := Fintype.ofFinite Q
            rw [Nat.card_eq_fintype_card]
            exact addOrderOf_dvd_card
          have hdvd_pk : addOrderOf (Multiplicative.toAdd x.1) ∣ ℓ ^ k := by
            rw [← hprod] at hord_card
            have hcop_ord : Nat.Coprime (addOrderOf (Multiplicative.toAdd x.1)) m :=
              Nat.Coprime.coprime_dvd_left hord (hm_cop.pow_left n)
            exact hcop_ord.dvd_of_dvd_mul_right hord_card
          exact addOrderOf_dvd_iff_nsmul_eq_zero.1 hdvd_pk⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    have hcard_p := card_pPrimarySubgroup (G := Multiplicative Q) ℓ
    have he2 : Nat.card (Multiplicative Q) = Nat.card Q :=
      Nat.card_congr Multiplicative.toAdd
    rw [Nat.card_congr eP, hcard_p, he2]
  -- Explicit bijection `ℤ_[ℓ] ⊗[ℤ] Q ≃+ Q_ℓ`!
  obtain ⟨u, hu⟩ := hm_unit.exists_left_inv
  have hkill_Q (q : Q) : (ℓ ^ k * m) • q = 0 := by
    rw [hprod]
    exact card_nsmul_eq_zero'
  have hm_mem (q : Q) : m • q ∈ Q_ℓ := by
    change ℓ ^ k • (m • q) = 0
    rw [← mul_nsmul', hkill_Q q]
  let _ : NeZero (ℓ ^ k) := ⟨pow_ne_zero k hℓ.ne_zero⟩
  have htoZMod_add (r s : ℤ_[ℓ]) (q : Q_ℓ) :
      ((PadicInt.toZModPow k (r + s)).val) • q =
        ((PadicInt.toZModPow k r).val) • q + ((PadicInt.toZModPow k s).val) • q := by
    rw [← add_nsmul, map_add]
    have hmod : (PadicInt.toZModPow k r + PadicInt.toZModPow k s).val ≡
        (PadicInt.toZModPow k r).val + (PadicInt.toZModPow k s).val [MOD ℓ ^ k] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp
    have hdvd : (((ℓ ^ k : ℕ) : ℤ)) ∣ (((PadicInt.toZModPow k r + PadicInt.toZModPow k s).val : ℤ) -
        ((PadicInt.toZModPow k r).val + (PadicInt.toZModPow k s).val : ℕ)) :=
      (Int.modEq_iff_dvd.1 (Int.natCast_modEq_iff.2 hmod.symm))
    obtain ⟨t, ht⟩ := hdvd
    have hq0 : (((ℓ ^ k : ℕ) : ℤ)) • q = 0 := by
      rw [natCast_zsmul]; exact Subtype.ext q.2
    rw [← sub_eq_zero, ← natCast_zsmul, ← natCast_zsmul, ← sub_smul, ht, mul_comm, mul_smul, hq0,
      smul_zero]
  let bilin : ℤ_[ℓ] →ₗ[ℤ] Q →ₗ[ℤ] Q_ℓ :=
    LinearMap.mk₂ ℤ
      (fun r q ↦ ((PadicInt.toZModPow k (r * u)).val) • ⟨m • q, hm_mem q⟩)
      (fun r s q ↦ by rw [add_mul]; exact htoZMod_add (r * u) (s * u) ⟨m • q, hm_mem q⟩)
      (fun a r q ↦ by
        rw [zsmul_eq_mul, mul_assoc]
        have h1 : ((PadicInt.toZModPow k ((a : ℤ_[ℓ]) * (r * u))).val : ℤ) • (⟨m • q, hm_mem q⟩ : Q_ℓ) =
            a • (((PadicInt.toZModPow k (r * u)).val : ℤ) • (⟨m • q, hm_mem q⟩ : Q_ℓ)) := by
          rw [smul_smul, ← sub_eq_zero, ← sub_smul]
          have hmod : (((PadicInt.toZModPow k ((a : ℤ_[ℓ]) * (r * u))).val : ℤ) : ZMod (ℓ ^ k)) =
              ((a * ((PadicInt.toZModPow k (r * u)).val : ℤ) : ℤ) : ZMod (ℓ ^ k)) := by
            push_cast
            rw [ZMod.natCast_zmod_val, map_mul, map_intCast, ZMod.natCast_zmod_val]
          have hdvd : (((ℓ ^ k : ℕ) : ℤ)) ∣ (((PadicInt.toZModPow k ((a : ℤ_[ℓ]) * (r * u))).val : ℤ) -
              a * ((PadicInt.toZModPow k (r * u)).val : ℤ)) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod, sub_self]
          obtain ⟨t, ht⟩ := hdvd
          have hq0 : (((ℓ ^ k : ℕ) : ℤ)) • (⟨m • q, hm_mem q⟩ : Q_ℓ) = 0 := by
            rw [natCast_zsmul]; exact Subtype.ext (hm_mem q)
          rw [ht, mul_comm, mul_smul, hq0, smul_zero]
        rw [natCast_zsmul, natCast_zsmul] at h1
        exact h1)
      (fun r q₁ q₂ ↦ by
        have hadd : (⟨m • (q₁ + q₂), hm_mem (q₁ + q₂)⟩ : Q_ℓ) =
            ⟨m • q₁, hm_mem q₁⟩ + ⟨m • q₂, hm_mem q₂⟩ := Subtype.ext (smul_add m q₁ q₂)
        rw [hadd, smul_add])
      (fun a r q ↦ by
        have hz : (⟨m • (a • q), hm_mem (a • q)⟩ : Q_ℓ) = a • ⟨m • q, hm_mem q⟩ :=
          Subtype.ext (smul_comm m a q)
        rw [hz, smul_comm])
  let fwd : (ℤ_[ℓ] ⊗[ℤ] Q) →+ Q_ℓ := (TensorProduct.lift bilin).toAddMonoidHom
  let bwd : Q_ℓ →+ (ℤ_[ℓ] ⊗[ℤ] Q) :=
    { toFun := fun q ↦ (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] q.1
      map_zero' := by simp
      map_add' := fun q₁ q₂ ↦ TensorProduct.tmul_add _ _ _ }
  have h_equiv : (ℤ_[ℓ] ⊗[ℤ] Q) ≃+ Q_ℓ :=
    AddEquiv.ofBijective fwd ⟨by
      -- Left inverse `bwd ∘ fwd = id`!
      have hleft : ∀ z : ℤ_[ℓ] ⊗[ℤ] Q, bwd (fwd z) = z := by
        intro z
        induction z using TensorProduct.inductionOn with
        | add x y hx hy => rw [map_add, map_add, hx, hy]
        | tmul r q =>
          change (1 : ℤ_[ℓ]) ⊗ₜ[ℤ] (((PadicInt.toZModPow k (r * u)).val) • (m • q)) = r ⊗ₜ[ℤ] q
          rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, nsmul_eq_mul, nsmul_eq_mul,
            mul_one]
          have hsub_mem : ((PadicInt.toZModPow k (r * u)).val : ℤ_[ℓ]) - r * u ∈
              Ideal.span {((ℓ : ℤ_[ℓ]) ^ k)} := by
            rw [← PadicInt.ker_toZModPow k, RingHom.mem_ker, map_sub, map_natCast,
              ZMod.natCast_zmod_val, sub_self]
          obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.1 hsub_mem
          have heq_ru : ((PadicInt.toZModPow k (r * u)).val : ℤ_[ℓ]) = r * u + (ℓ : ℤ_[ℓ]) ^ k * s := by
            linear_combination hs
          have hmul_m : ((PadicInt.toZModPow k (r * u)).val : ℤ_[ℓ]) * (m : ℤ_[ℓ]) =
              r + ((ℓ ^ k * m : ℕ) : ℤ_[ℓ]) * s := by
            rw [heq_ru, add_mul, mul_assoc, hu, mul_one]
            push_cast; ring
          rw [mul_comm (m : ℤ_[ℓ]), hmul_m, TensorProduct.add_tmul]
          have hzero : (((ℓ ^ k * m : ℕ) : ℤ_[ℓ]) * s) ⊗ₜ[ℤ] q = 0 := by
            rw [← nsmul_eq_mul, TensorProduct.smul_tmul, hkill_Q q, TensorProduct.tmul_zero]
          rw [hzero, add_zero]
      exact Function.LeftInverse.injective hleft, by
      -- Right inverse `fwd ∘ bwd = id`!
      intro q
      refine ⟨bwd q, ?_⟩
      change ((PadicInt.toZModPow k ((1 : ℤ_[ℓ]) * u)).val) • (⟨m • q.1, hm_mem q.1⟩ : Q_ℓ) = q
      rw [one_mul]
      apply Subtype.ext
      change ((PadicInt.toZModPow k u).val) • (m • q.1) = q.1
      rw [← mul_nsmul']
      have hmod : (((PadicInt.toZModPow k u).val * m : ℕ) : ZMod (ℓ ^ k)) = 1 := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        have hu' := congrArg (PadicInt.toZModPow k) hu
        rw [map_mul, map_natCast, map_one] at hu'
        exact hu'
      have hdvd : (((ℓ ^ k : ℕ) : ℤ)) ∣ (((PadicInt.toZModPow k u).val * m : ℕ) : ℤ) - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_one, hmod,
          sub_self]
      obtain ⟨t, ht⟩ := hdvd
      have hq0 : (((ℓ ^ k : ℕ) : ℤ)) • q.1 = 0 := by rw [natCast_zsmul]; exact q.2
      have h1 : (((PadicInt.toZModPow k u).val * m : ℕ) : ℤ) • q.1 - (1 : ℤ) • q.1 = 0 := by
        rw [← sub_smul, ht, mul_comm, mul_smul, hq0, smul_zero]
      rw [natCast_zsmul, one_smul, sub_eq_zero] at h1
      exact h1⟩
  have hfin : Finite (ℤ_[ℓ] ⊗[ℤ] Q) := Finite.of_equiv Q_ℓ h_equiv.symm.toEquiv
  have hcard_tensor : Nat.card (ℤ_[ℓ] ⊗[ℤ] Q) = ℓ ^ k := by
    rw [Nat.card_congr h_equiv.toEquiv, hQ_ℓ_card]
  have hlen_lt : Module.length ℤ_[ℓ] (ℤ_[ℓ] ⊗[ℤ] Q) < ⊤ := Module.length_ne_top.lt_top
  have hpow := New.card_eq_pow_length (R := ℤ_[ℓ]) (X := ℤ_[ℓ] ⊗[ℤ] Q) hlen_lt
  -- `Nat.card (IsLocalRing.ResidueField ℤ_[ℓ]) = ℓ`.
  have hres_card : Nat.card (IsLocalRing.ResidueField ℤ_[ℓ]) = ℓ := by
    have hmax : IsLocalRing.maximalIdeal ℤ_[ℓ] = Ideal.span {(ℓ : ℤ_[ℓ])} :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer (ℓ : ℤ_[ℓ])).1 PadicInt.irreducible_p
    have hker : RingHom.ker (PadicInt.toZModPow 1 : ℤ_[ℓ] →+* ZMod (ℓ ^ 1)) =
        IsLocalRing.maximalIdeal ℤ_[ℓ] := by
      rw [PadicInt.ker_toZModPow 1, pow_one, hmax]
    have hsurj : Function.Surjective (PadicInt.toZModPow 1 : ℤ_[ℓ] →+* ZMod (ℓ ^ 1)) :=
      ZMod.ringHom_surjective _
    let eRes : IsLocalRing.ResidueField ℤ_[ℓ] ≃+* ZMod (ℓ ^ 1) :=
      (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    rw [Nat.card_congr eRes.toEquiv, Nat.card_eq_fintype_card, ZMod.card, pow_one]
  rw [hcard_tensor, hres_card] at hpow
  have hlift : (Module.length ℤ_[ℓ] (ℤ_[ℓ] ⊗[ℤ] Q)).lift hlen_lt = k :=
    (Nat.pow_right_injective hℓ.one_lt hpow).symm
  cases hL : Module.length ℤ_[ℓ] (ℤ_[ℓ] ⊗[ℤ] Q) with
  | top => exact absurd hL hlen_lt.ne
  | coe n =>
    simp only [hL] at hlift
    exact congrArg (Nat.cast (R := ℕ∞)) hlift

private lemma length_quotient_span_eq_of_algEquiv {O R S : Type} [CommRing O] [CommRing R]
    [CommRing S] [Algebra O R] [Algebra O S] (e : R ≃ₐ[O] S) {x : R} {y : S} (hxy : e x = y) :
    Module.length O (R ⧸ Ideal.span {x}) = Module.length O (S ⧸ Ideal.span {y}) := by
  subst hxy
  have hmap : Ideal.span {e x} = (Ideal.span {x}).map e.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  let eQ : (R ⧸ Ideal.span {x}) ≃ₗ[O] (S ⧸ Ideal.span {e x}) :=
    { (Ideal.quotientEquiv _ _ e.toRingEquiv hmap).toAddEquiv with
      map_smul' := fun r q ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
        change Ideal.Quotient.mk _ (e (r • a)) = r • Ideal.Quotient.mk _ (e a)
        rw [map_smul]; rfl }
  exact eQ.length_eq

private lemma length_det_eq_of_minus_presentation {G : Type} [CommGroup G]
    (cAut : G) {O : Type} [CommRing O] [New.DVR O]
    [Module.Free O (minusGroupRing O G cAut)] [Module.Finite O (minusGroupRing O G cAut)]
    (N : Type) [AddCommGroup N] [Module ℤ[G] N]
    {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) (minusGroupRing O G cAut))
    (ePres :
      letI : Algebra ℤ[G] (minusGroupRing O G cAut) :=
        New.OddPart.RitterWeiss.Tate.minusScalarAlgebra O cAut
      (minusGroupRing O G cAut ⊗[ℤ[G]] N) ≃ₗ[minusGroupRing O G cAut]
        ((Fin n → minusGroupRing O G cAut) ⧸ LinearMap.range (Matrix.toLin' A_mat))) :
    Module.length O (minusGroupRing O G cAut ⧸ Ideal.span {A_mat.det}) =
      Module.length O (O ⊗[ℤ] (N ⧸ New.OddPart.RitterWeiss.Tate.normImage cAut N)) := by
  let : Algebra ℤ[G] (minusGroupRing O G cAut) :=
    New.OddPart.RitterWeiss.Tate.minusScalarAlgebra O cAut
  have h1 : Module.length O
      ((Fin n → minusGroupRing O G cAut) ⧸ LinearMap.range (Matrix.toLin' A_mat)) =
      Module.length O (minusGroupRing O G cAut ⧸ Ideal.span {A_mat.det}) :=
    New.length_quotient_range_toLin'_eq_length_quotient_span_det (O := O) A_mat
  have h2 : Module.length O (minusGroupRing O G cAut ⊗[ℤ[G]] N) =
      Module.length O
        ((Fin n → minusGroupRing O G cAut) ⧸ LinearMap.range (Matrix.toLin' A_mat)) :=
    (ePres.restrictScalars O).length_eq
  have h3 : Module.length O (minusGroupRing O G cAut ⊗[ℤ[G]] N) =
      Module.length O (O ⊗[ℤ] (N ⧸ New.OddPart.RitterWeiss.Tate.normImage cAut N)) :=
    (New.OddPart.RitterWeiss.Tate.minusModuleCoefficientLinear O cAut N).length_eq
  exact h1.symm.trans (h2.symm.trans h3)

end GroupRingNormAndLength

section DyadicRibetIndex

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]

local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
local instance (b : ℕ) : Algebra (maximalRealSubfield E) (New.OddPart.layerField 2 E b) :=
  New.OddPart.RitterWeiss.Tate.layerBaseAlgebra b
local instance (b : ℕ) : CommGroup (New.OddPart.layerField 2 E b ≃ₐ[maximalRealSubfield E]
    New.OddPart.layerField 2 E b) := layerAutCommGroup 2 E b

local instance (b : ℕ) :
    Algebra ℤ[New.OddPart.layerField 2 E b ≃ₐ[maximalRealSubfield E] New.OddPart.layerField 2 E b]
      (minusGroupRing ℤ_[2]
        (New.OddPart.layerField 2 E b ≃ₐ[maximalRealSubfield E] New.OddPart.layerField 2 E b)
        (New.OddPart.RitterWeiss.Tate.layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true)) :=
  New.OddPart.RitterWeiss.Tate.minusScalarAlgebra ℤ_[2] _

/-- **DIRECT DYADIC `ERH.DKRibet.RibetIndexComparison` PRODUCER ON `DyadicLayerIndex`'s ACTUAL CONE `M`:**
for EVERY CM field `E`, EVERY layer `b : ℕ`, EVERY `IsRelSymbol 2 E η`, EVERY smoothing prime `𝔮`
with `η 𝔮 ≠ 0` and `∀ r, r.Prime → (r : 𝓞 E⁺) ∈ 𝔮 → [E⁺ : ℚ] + 1 < r`, ANY compatible fundamental
classes `(z, p, h)` defining `DyadicLayerIndex`'s fixed-dyadic cone `M`, ANY square presentation
`A ⊗[ℤ[G]] M ≃ₗ[A] A^n / A_mat A^n` over `A = minusGroupRing ℤ_[2] G c`, and ANY integral
Stickelberger coefficients `θ_fix : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ` whose odd-character sums match the
`B_F`-depleted, `𝔮`-smoothed `L(0, ψ)`:
supplies `ERH.DKRibet.RibetIndexComparison A_mat.det (algebraMap ℤ[G] A (inverseClassTheta b θ_fix))`
UNCONDITIONALLY (via `RibetIndexComparison.integralLength` over `O = ℤ_[2]`)! -/
theorem dyadic_ribetIndexComparison_of_layer_cone
    (b : ℕ) (prime : New.FinPlace (maximalRealSubfield E))
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : New.OddPart.IsRelSymbol 2 E η)
    (hηq : η prime.asIdeal ≠ 0)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ prime.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r) :
    let base := maximalRealSubfield E
    let H := New.OddPart.layerField 2 E b
    let G := H ≃ₐ[base] H
    let cAut := New.OddPart.RitterWeiss.Tate.layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
    let A := minusGroupRing ℤ_[2] G cAut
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
    let _ : Fintype (Gal(New.Ω / base) ⧸ U.toSubgroup) := Fintype.ofFinite _
    let B_F := ((New.placesDividing base 2).toFinite.toFinset).filter fun v ↦
      c ∈ (New.decompGroup Gal(New.Ω / base) (New.placeOver v)).map (QuotientGroup.mk' U.toSubgroup)
    ∀ (z : New.Z2 (New.OddPart.RitterWeiss.Tate.galoisClassRep base H))
      (p : ∀ j, New.Z2 (New.OddPart.RitterWeiss.Tate.orbitLocalRep (F := base) fixed arch i₀ j))
      (h : ∀ j, New.OddPart.RitterWeiss.Tate.CompatibleClasses (p j) z
        (New.OddPart.RitterWeiss.Tate.subgroupIncl (D j)) (emb j))
      {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) A)
      (θ_fix : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ),
      let u := New.OddPart.RitterWeiss.Tate.cmFixedResidualCoefficient
        (New.OddPart.RitterWeiss.Tate.dyadicPlaces (E := E) b)
        (New.OddPart.RitterWeiss.Tate.dyadicPlaces_stable (E := E) b)
        smoothAt (New.OddPart.RitterWeiss.Tate.layerSmoothing_stable (E := E) b prime)
      let M := New.OddPart.RitterWeiss.Tate.AssembledModule z D p emb h u
      Nonempty ((A ⊗[ℤ[G]] M) ≃ₗ[A] ((Fin n → A) ⧸ LinearMap.range (Matrix.toLin' A_mat))) →
      (∀ (ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ), ψ c ≠ 1 →
        (∑ g : Gal(New.Ω / base) ⧸ U.toSubgroup,
          (New.qzToComplex (ψ g) : ℂ) * (θ_fix (layerPlusEmb 2 E b g) : ℂ)) =
        (∏ v ∈ B_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
        (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) prime.asIdeal * (prime.q : ℂ)) *
        New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0) →
      ERH.DKRibet.RibetIndexComparison A_mat.det
        (algebraMap ℤ[G] A (New.OddPart.RitterWeiss.Tate.inverseClassTheta (E := E) b θ_fix)) := by
  intro base H G cAut A fixed arch smoothAt w₀ i₀ D emb U c hFinG hFintypeG B_F
    z p h n A_mat θ_fix u M ⟨ePres⟩ hθ_eval
  let : NeZero (2 ^ b) := ⟨pow_ne_zero b Nat.prime_two.ne_zero⟩
  let cyc := New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (2 ^ b)
  let _ : Fintype cyc.range := Fintype.ofFinite cyc.range
  let _ : Fintype (cyc.range →* Multiplicative New.QZ) := Fintype.ofFinite _
  let _ : Fintype ((Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
  -- `A ≃ₐ[ℤ_[2]] MonoidAlgebra ℤ_[2] cyc.range` gives `Module.Free ℤ_[2] A` and `Module.Finite ℤ_[2] A`.
  let eA : A ≃ₐ[ℤ_[2]] MonoidAlgebra ℤ_[2] cyc.range :=
    minusGroupRingLayerEquivCyc (ℓ := 2) (E := E) ℤ_[2] b
  let bA : Module.Basis cyc.range ℤ_[2] A := (monoidAlgebraBasis ℤ_[2] cyc.range).map eA.symm.toLinearEquiv
  let _ : Module.Free ℤ_[2] A := Module.Free.of_basis bA
  let _ : Module.Finite ℤ_[2] A := Module.Finite.of_basis bA
  -- Define the integral Stickelberger element `xZ : MonoidAlgebra ℤ cyc.range`.
  let xZ : MonoidAlgebra ℤ cyc.range :=
    New.OddPart.groupRingInvolution ℤ cyc.range
      (New.OddPart.stickelbergerElemSharpR fun a : cyc.range ↦ θ_fix (a.1, 1) - θ_fix (-a.1, -1))
  -- Under `eA`, `algebraMap ℤ[G] A (inverseClassTheta b θ_fix)` equals `map xZ`!
  have heA_theta : eA (algebraMap ℤ[G] A (New.OddPart.RitterWeiss.Tate.inverseClassTheta (E := E) b θ_fix)) =
      MonoidAlgebra.mapAlgHom cyc.range (Algebra.ofId ℤ ℤ_[2]) xZ := by
    rw [minusGroupRingLayerEquivCyc_inverseClassTheta_two ℤ_[2] b θ_fix]
    have hxZ' : xZ = New.OddPart.stickelbergerElemR (R := ℤ)
        (fun a : cyc.range ↦ θ_fix (a.1, 1) - θ_fix (-a.1, -1)) :=
      New.OddPart.groupRingInvolution_stickelbergerElemSharpR _
    rw [New.OddPart.groupRingInvolution_stickelbergerElemSharpR, hxZ']
    unfold New.OddPart.stickelbergerElemR
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [MonoidAlgebra.mapAlgHom_single]
    simp
  -- Compute `|(Algebra.norm ℤ xZ : ℤ)| = Nat.card (M ⧸ normImage cAut M)`!
  have hnorm_abs : ((Algebra.norm ℤ xZ).natAbs : ℝ) =
      (Nat.card (M ⧸ New.OddPart.RitterWeiss.Tate.normImage cAut M) : ℝ) := by
    have h1 : ((Algebra.norm ℤ xZ).natAbs : ℝ) = ‖((Algebra.norm ℤ xZ : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [h1, algebraNorm_monoidAlgebra_int_eq_prod_chars xZ]
    -- Reindex characters along `oddCharEquivCycChar b` and `ψ ↦ ψ⁻¹`!
    have hcoeff_xZ (a : cyc.range) : xZ.coeff a = θ_fix ((a⁻¹).1, 1) - θ_fix (-(a⁻¹).1, -1) := by
      have h2 : xZ = New.OddPart.stickelbergerElemR fun g : cyc.range ↦ θ_fix (g.1, 1) - θ_fix (-g.1, -1) :=
        New.OddPart.groupRingInvolution_stickelbergerElemSharpR _
      rw [h2]
      have h3 := New.OddPart.stickelbergerElemR_coeff_inv (R := ℤ)
        (fun g : cyc.range ↦ θ_fix (g.1, 1) - θ_fix (-g.1, -1)) a⁻¹
      simpa using h3
    have hsum_chi (χ : cyc.range →* Multiplicative New.QZ) :
        (∑ a : cyc.range, (New.qzToComplex (χ a) : ℂ) * (xZ.coeff a : ℂ)) =
          ∑ a : cyc.range, (New.qzToComplex (χ⁻¹ a) : ℂ) * ((θ_fix (a.1, 1) - θ_fix (-a.1, -1) : ℤ) : ℂ) := by
      refine Fintype.sum_equiv (Equiv.inv cyc.range) _ _ fun a ↦ ?_
      rw [hcoeff_xZ]
      simp [Equiv.inv_apply]
    simp_rw [hsum_chi]
    rw [Fintype.prod_equiv (Equiv.inv (cyc.range →* Multiplicative New.QZ)) _
      (fun χ : cyc.range →* Multiplicative New.QZ ↦
        ∑ a : cyc.range, (New.qzToComplex (χ a) : ℂ) * ((θ_fix (a.1, 1) - θ_fix (-a.1, -1) : ℤ) : ℂ))
      fun χ ↦ by simp]
    let eOdd := oddCharEquivCycChar (ℓ := 2) (E := E) b
    rw [← Fintype.prod_equiv eOdd _ _ fun _ ↦ rfl]
    have hprod_sub :
        (∏ ψ : {ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ // ψ c ≠ 1},
          ∑ a : cyc.range, (New.qzToComplex (eOdd ψ a) : ℂ) *
            ((θ_fix (a.1, 1) - θ_fix (-a.1, -1) : ℤ) : ℂ)) =
        ∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ((∏ v ∈ B_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
           (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) prime.asIdeal * (prime.q : ℂ)) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0) := by
      refine Finset.prod_bij (fun ψ _ ↦ ψ.1)
        (fun ψ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, ψ.2⟩)
        (fun ψ₁ _ ψ₂ _ heq ↦ Subtype.ext heq)
        (fun ψ hψ ↦ ⟨⟨ψ, (Finset.mem_filter.1 hψ).2⟩, Finset.mem_univ _, rfl⟩)
        (fun ψ _ ↦ ?_)
      rw [sum_qzToComplex_cyc_signed_eq_layerPlus (ℓ := 2) (E := E) b θ_fix ψ.1 ψ.2]
      exact hθ_eval ψ.1 ψ.2
    rw [hprod_sub]
    exact norm_prod_odd_smoothed_fixed_dyadic_L_zero_eq_card_layer_cone b prime hη hηq hchar z p h
  have hnorm_nat : (Algebra.norm ℤ xZ).natAbs =
      Nat.card (M ⧸ New.OddPart.RitterWeiss.Tate.normImage cAut M) := by
    exact_mod_cast hnorm_abs
  have hdisj : Disjoint (↑(New.OddPart.RitterWeiss.Tate.dyadicPlaces (E := E) b) : Set (New.FinPlace H))
      smoothAt := by
    rw [New.OddPart.RitterWeiss.Tate.dyadicPlaces_coe]
    refine New.OddPart.disjoint_placesDividing_layerPlacesAbove fun h2 ↦ ?_
    have hbad : Module.finrank ℚ base + 1 < 2 := hchar 2 Nat.prime_two (by simpa using h2)
    have hpos : 0 < Module.finrank ℚ base := Module.finrank_pos
    omega
  have hfin_M : Finite (M ⧸ New.OddPart.RitterWeiss.Tate.normImage cAut M) := by
    have hc_eq : cAut = New.OddPart.RitterWeiss.Tate.cmConjugation base H :=
      AlgEquiv.ext (New.OddPart.twistAutLayerField_star b)
    rw [hc_eq]
    exact (New.OddPart.RitterWeiss.Tate.cm_fixed_ray_order _ _ w₀ smoothAt _ hdisj
      (New.OddPart.finite_layerPlacesAbove b prime) z p h).1
  have hnorm_ne : Algebra.norm ℤ xZ ≠ 0 := by
    intro h0
    have h0' : (Algebra.norm ℤ xZ).natAbs = 0 := by rw [h0]; rfl
    exact (@Nat.card_pos _ ⟨0⟩ hfin_M).ne' (hnorm_nat.symm.trans h0')
  -- Compute `Module.length ℤ_[2] (A ⧸ Ideal.span {theta})` via `eA`.
  let _ : New.DVR ℤ_[2] := {}
  let thetaA : A := algebraMap ℤ[G] A (New.OddPart.RitterWeiss.Tate.inverseClassTheta (E := E) b θ_fix)
  have hlen_theta :
      Module.length ℤ_[2] (A ⧸ Ideal.span {thetaA}) =
      ((Nat.card (M ⧸ New.OddPart.RitterWeiss.Tate.normImage cAut M)).factorization 2 : ℕ∞) :=
    (length_quotient_span_eq_of_algEquiv eA heA_theta).trans <|
      (length_quotient_span_monoidAlgebra_padicInt xZ hnorm_ne).trans
        (congrArg (fun k ↦ (k.factorization 2 : ℕ∞)) hnorm_nat)
  -- Compute `Module.length ℤ_[2] (A ⧸ Ideal.span {A_mat.det})` via `ePres` & `minusModuleCoefficientLinear`.
  have hlen_det :
      Module.length ℤ_[2] (A ⧸ Ideal.span {A_mat.det}) =
      ((Nat.card (M ⧸ New.OddPart.RitterWeiss.Tate.normImage cAut M)).factorization 2 : ℕ∞) :=
    (length_det_eq_of_minus_presentation cAut M A_mat ePres).trans
      (@length_padicInt_tensor_finite 2 _ (M ⧸ New.OddPart.RitterWeiss.Tate.normImage cAut M) _ hfin_M)
  exact ERH.DKRibet.RibetIndexComparison.integralLength (O := ℤ_[2])
    (by rw [hlen_theta]; exact WithTop.coe_ne_top)
    (hlen_det.trans hlen_theta.symm)

/-- **Dyadic "inclusion implies equality" on `DyadicLayerIndex`'s actual cone `M`:**
if `A_mat.det ∈ Ideal.span {algebraMap ℤ[G] A (inverseClassTheta b θ_fix)}`, then
`Ideal.span {A_mat.det} = Ideal.span {algebraMap ℤ[G] A (inverseClassTheta b θ_fix)}`! -/
theorem dyadic_span_det_eq_span_theta_of_mem
    (b : ℕ) (prime : New.FinPlace (maximalRealSubfield E))
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : New.OddPart.IsRelSymbol 2 E η)
    (hηq : η prime.asIdeal ≠ 0)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ prime.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r) :
    let base := maximalRealSubfield E
    let H := New.OddPart.layerField 2 E b
    let G := H ≃ₐ[base] H
    let cAut := New.OddPart.RitterWeiss.Tate.layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
    let A := minusGroupRing ℤ_[2] G cAut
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
    let _ : Fintype (Gal(New.Ω / base) ⧸ U.toSubgroup) := Fintype.ofFinite _
    let B_F := ((New.placesDividing base 2).toFinite.toFinset).filter fun v ↦
      c ∈ (New.decompGroup Gal(New.Ω / base) (New.placeOver v)).map (QuotientGroup.mk' U.toSubgroup)
    ∀ (z : New.Z2 (New.OddPart.RitterWeiss.Tate.galoisClassRep base H))
      (p : ∀ j, New.Z2 (New.OddPart.RitterWeiss.Tate.orbitLocalRep (F := base) fixed arch i₀ j))
      (h : ∀ j, New.OddPart.RitterWeiss.Tate.CompatibleClasses (p j) z
        (New.OddPart.RitterWeiss.Tate.subgroupIncl (D j)) (emb j))
      {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) A)
      (θ_fix : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ),
      let u := New.OddPart.RitterWeiss.Tate.cmFixedResidualCoefficient
        (New.OddPart.RitterWeiss.Tate.dyadicPlaces (E := E) b)
        (New.OddPart.RitterWeiss.Tate.dyadicPlaces_stable (E := E) b)
        smoothAt (New.OddPart.RitterWeiss.Tate.layerSmoothing_stable (E := E) b prime)
      let M := New.OddPart.RitterWeiss.Tate.AssembledModule z D p emb h u
      let thetaA : A := algebraMap ℤ[G] A
        (New.OddPart.RitterWeiss.Tate.inverseClassTheta (E := E) b θ_fix)
      Nonempty ((A ⊗[ℤ[G]] M) ≃ₗ[A] ((Fin n → A) ⧸ LinearMap.range (Matrix.toLin' A_mat))) →
      (∀ (ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ), ψ c ≠ 1 →
        (∑ g : Gal(New.Ω / base) ⧸ U.toSubgroup,
          (New.qzToComplex (ψ g) : ℂ) * (θ_fix (layerPlusEmb 2 E b g) : ℂ)) =
        (∏ v ∈ B_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
        (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) prime.asIdeal * (prime.q : ℂ)) *
        New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0) →
      A_mat.det ∈ Ideal.span {thetaA} →
      Ideal.span {A_mat.det} = Ideal.span {thetaA} := by
  intro base H G cAut A fixed arch smoothAt w₀ i₀ D emb U c hFinG hFintypeG B_F
    z p h n A_mat θ_fix u M thetaA hPres hθ_eval hmem
  exact (dyadic_ribetIndexComparison_of_layer_cone b prime hη hηq hchar z p h A_mat θ_fix
    hPres hθ_eval).span_eq hmem

end DyadicRibetIndex

/-! ## Part 4B: Odd-prime (`p ≠ 2`) Selmer `ℤ_[p]`-length & `RibetIndexComparison` producers -/

section OddSelmerRibetIndex

/-- If `f : A →+ B` has kernel and cokernel killed by `2` (`∀ a, f a = 0 → 2 • a = 0` and
`∀ b, ∃ a, f a = 2 • b`), then for every odd prime `p ≠ 2`, `1 ⊗ f` is a `ℤ_[p]`-linear
isomorphism `(ℤ_[p] ⊗[ℤ] A) ≃ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ] B)`. -/
def padicIntTensorEquivOfTwoKill (p : ℕ) [New.ThePrime p] (hp : p ≠ 2)
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (hker : ∀ a : A, f a = 0 → 2 • a = 0)
    (hcoker : ∀ b : B, ∃ a : A, f a = 2 • b) :
    (ℤ_[p] ⊗[ℤ] A) ≃ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ] B) := by
  have hp_prime : p.Prime := Fact.out
  have h2_unit : IsUnit ((2 : ℕ) : ℤ_[p]) :=
    isUnit_natCast_padicInt_of_not_dvd p fun hdvd ↦
      hp ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).1 hdvd)
  let u : ℤ_[p] := Classical.choose h2_unit.exists_left_inv
  have hu : u * ((2 : ℕ) : ℤ_[p]) = 1 := Classical.choose_spec h2_unit.exists_left_inv
  have h2_kill_tmul (r : ℤ_[p]) (a : A) (ha : 2 • a = 0) : r ⊗ₜ[ℤ] a = 0 := by
    calc r ⊗ₜ[ℤ] a = ((r * u) * ((2 : ℕ) : ℤ_[p])) ⊗ₜ[ℤ] a := by
          rw [mul_assoc, hu, mul_one]
      _ = (2 • (r * u)) ⊗ₜ[ℤ] a := by rw [nsmul_eq_mul, mul_comm]
      _ = (r * u) ⊗ₜ[ℤ] (2 • a) := by rw [TensorProduct.smul_tmul]
      _ = 0 := by rw [ha, TensorProduct.tmul_zero]
  let fwd : (ℤ_[p] ⊗[ℤ] A) →ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ] B) :=
    LinearMap.baseChange ℤ_[p] f.toIntLinearMap
  have hlift_eq (b : B) (a₁ a₂ : A) (h₁ : f a₁ = 2 • b) (h₂ : f a₂ = 2 • b) (r : ℤ_[p]) :
      r ⊗ₜ[ℤ] a₁ = r ⊗ₜ[ℤ] a₂ := by
    rw [← sub_eq_zero, ← TensorProduct.tmul_sub]
    exact h2_kill_tmul r (a₁ - a₂) (hker (a₁ - a₂) (by rw [map_sub, h₁, h₂, sub_self]))
  let liftA (b : B) : A := Classical.choose (hcoker b)
  have hliftA (b : B) : f (liftA b) = 2 • b := Classical.choose_spec (hcoker b)
  let invBilin : ℤ_[p] →ₗ[ℤ] B →ₗ[ℤ] (ℤ_[p] ⊗[ℤ] A) :=
    LinearMap.mk₂ ℤ
      (fun r b ↦ (r * u) ⊗ₜ[ℤ] liftA b)
      (fun r₁ r₂ b ↦ by rw [add_mul, TensorProduct.add_tmul])
      (fun m r b ↦ by
        rw [zsmul_eq_mul, mul_assoc, ← zsmul_eq_mul, TensorProduct.smul_tmul'])
      (fun r b₁ b₂ ↦ by
        rw [← TensorProduct.tmul_add]
        exact hlift_eq (b₁ + b₂) (liftA (b₁ + b₂)) (liftA b₁ + liftA b₂)
          (hliftA (b₁ + b₂)) (by rw [map_add, hliftA, hliftA, smul_add]) (r * u))
      (fun m r b ↦ by
        rw [← TensorProduct.tmul_smul]
        exact hlift_eq (m • b) (liftA (m • b)) (m • liftA b)
          (hliftA (m • b)) (by rw [map_zsmul, hliftA, smul_comm]) (r * u))
  let invAdd : (ℤ_[p] ⊗[ℤ] B) →+ (ℤ_[p] ⊗[ℤ] A) := (TensorProduct.lift invBilin).toAddMonoidHom
  refine LinearEquiv.ofBijective fwd ⟨?_, ?_⟩
  · have hleft : ∀ z : ℤ_[p] ⊗[ℤ] A, invAdd (fwd z) = z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul r a =>
        have hfwd : fwd (r ⊗ₜ[ℤ] a) = r ⊗ₜ[ℤ] f a := LinearMap.baseChange_tmul _ _ _
        rw [hfwd]
        change (r * u) ⊗ₜ[ℤ] liftA (f a) = r ⊗ₜ[ℤ] a
        rw [hlift_eq (f a) (liftA (f a)) (2 • a) (hliftA (f a)) (map_nsmul f 2 a) (r * u),
          ← TensorProduct.smul_tmul, nsmul_eq_mul, mul_comm ((2 : ℕ) : ℤ_[p]), mul_assoc,
          hu, mul_one]
    exact Function.LeftInverse.injective hleft
  · intro z
    refine ⟨invAdd z, ?_⟩
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul r b =>
      have hinv : invAdd (r ⊗ₜ[ℤ] b) = (r * u) ⊗ₜ[ℤ] liftA b := rfl
      rw [hinv, LinearMap.baseChange_tmul]
      change (r * u) ⊗ₜ[ℤ] f (liftA b) = r ⊗ₜ[ℤ] b
      rw [hliftA b, ← TensorProduct.smul_tmul, nsmul_eq_mul, mul_comm ((2 : ℕ) : ℤ_[p]), mul_assoc,
        hu, mul_one]

lemma padicIntTensorEquivOfTwoKill_tmul (p : ℕ) [New.ThePrime p] (hp : p ≠ 2)
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (hker : ∀ a : A, f a = 0 → 2 • a = 0)
    (hcoker : ∀ b : B, ∃ a : A, f a = 2 • b) (r : ℤ_[p]) (a : A) :
    padicIntTensorEquivOfTwoKill p hp f hker hcoker (r ⊗ₜ[ℤ] a) = r ⊗ₜ[ℤ] f a := by
  change LinearMap.baseChange ℤ_[p] f.toIntLinearMap (r ⊗ₜ[ℤ] a) = r ⊗ₜ[ℤ] f a
  exact LinearMap.baseChange_tmul _ _ _

/-- **Invariance of the odd `p`-adic minus Selmer module under `c`-fixed places:**
for every odd prime `p ≠ 2`, every `G`-stable set `S₀` of `c`-fixed finite places
(`∀ w ∈ S₀, primeAct c⁻¹ w = w`), and every `G`-stable `S'`, the shrinking map induces a
`ℤ_[p]`-linear isomorphism
`ℤ_[p] ⊗[ℤ] Sel.Minus S₀ S' c ≃ₗ[ℤ_[p]] ℤ_[p] ⊗[ℤ] Sel.Minus ∅ S' c`. -/
def selMinusShrinkFixedEquiv (p : ℕ) [New.ThePrime p] (hp : p ≠ 2)
    {H : Type} [Field H] [NumberField H] {G : Type*} [Group G] [MulSemiringAction G H]
    (S₀ S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S₀] [StablePrimes G S']
    (c : G) (hfix : ∀ w ∈ S₀, primeAct c⁻¹ w = w) :
    (ℤ_[p] ⊗[ℤ] Sel.Minus S₀ S' c) ≃ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ] Sel.Minus ∅ S' c) := by
  let shrinkM : Sel.Minus S₀ S' c →+ Sel.Minus ∅ S' c :=
    QuotientAddGroup.map _ _ (Sel.shrink (Set.empty_subset S₀) S') (by
      rintro _ ⟨y, rfl⟩
      refine AddSubgroup.mem_comap.2 ⟨Sel.shrink (Set.empty_subset S₀) S' y, ?_⟩
      change Sel.shrink (Set.empty_subset S₀) S' y + c • Sel.shrink (Set.empty_subset S₀) S' y =
        Sel.shrink (Set.empty_subset S₀) S' (y + c • y)
      rw [map_add, Sel.shrink_smul])
  have hshrink_surj : Function.Surjective (Sel.shrink (H := H) (Set.empty_subset S₀) S') := by
    intro y
    obtain ⟨φ, rfl⟩ := Sel.mk_surjective ∅ S' y
    exact ⟨Sel.mk H S₀ S' φ, rfl⟩
  have hshrinkM_surj : Function.Surjective shrinkM := fun x ↦ by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨z, rfl⟩ := hshrink_surj y
    exact ⟨QuotientAddGroup.mk z, rfl⟩
  refine padicIntTensorEquivOfTwoKill p hp shrinkM ?_ (fun b ↦ ?_)
  · intro x hx
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hmem_plus : Sel.shrink (Set.empty_subset S₀) S' y ∈ Sel.plusRange ∅ S' c :=
      (QuotientAddGroup.eq_zero_iff _).1 hx
    obtain ⟨z, hz⟩ := hmem_plus
    obtain ⟨y₁, rfl⟩ := hshrink_surj z
    have hker_y : y - (y₁ + c • y₁) ∈ (Sel.shrink (Set.empty_subset S₀) S').ker := by
      rw [AddMonoidHom.mem_ker, map_sub, map_add, Sel.shrink_smul]
      change Sel.shrink (Set.empty_subset S₀) S' y₁ + c • Sel.shrink (Set.empty_subset S₀) S' y₁ =
        Sel.shrink (Set.empty_subset S₀) S' y at hz
      change Sel.shrink (Set.empty_subset S₀) S' y -
        (Sel.shrink (Set.empty_subset S₀) S' y₁ + c • Sel.shrink (Set.empty_subset S₀) S' y₁) = 0
      rw [hz, sub_self]
    rw [← Sel.range_removedPlaceMap H (Set.empty_subset S₀) S'] at hker_y
    obtain ⟨a, ha⟩ := hker_y
    have hc_fix : c • (y - (y₁ + c • y₁)) = y - (y₁ + c • y₁) := by
      rw [← ha, Sel.smul_removedPlaceMap]
      congr 1
      funext w
      have hw : primeAct c⁻¹ w.1 = w.1 := hfix w.1 w.2.1
      congr 1
      exact Subtype.ext hw
    have h2_diff : 2 • (y - (y₁ + c • y₁)) ∈ Sel.plusRange S₀ S' c := by
      refine ⟨y - (y₁ + c • y₁), ?_⟩
      change (y - (y₁ + c • y₁)) + c • (y - (y₁ + c • y₁)) = _
      rw [hc_fix, two_nsmul]
    have h2_y₁ : 2 • (y₁ + c • y₁) ∈ Sel.plusRange S₀ S' c :=
      (Sel.plusRange S₀ S' c).nsmul_mem ⟨y₁, rfl⟩ 2
    have h2_y : 2 • y ∈ Sel.plusRange S₀ S' c := by
      have heq : 2 • y = 2 • (y - (y₁ + c • y₁)) + 2 • (y₁ + c • y₁) := by
        rw [← smul_add, sub_add_cancel]
      rw [heq]
      exact (Sel.plusRange S₀ S' c).add_mem h2_diff h2_y₁
    exact (QuotientAddGroup.eq_zero_iff (2 • y)).2 h2_y
  · obtain ⟨a, ha⟩ := hshrinkM_surj b
    exact ⟨2 • a, by rw [map_nsmul, ha]⟩

/-- **Dasgupta–Kakde Lemma 3.1 (exact `ℤ_[p]`-isomorphism `Sel_∅^T(H)⁻ ⊗ ℤ_[p] ≃ Cl^T(H)^{∨,-} ⊗ ℤ_[p]`):**
for every odd prime `p ≠ 2`, number field `H`, `G`-stable `S'`, modulus `n > 0` killing `Cl^{S'}(H)`,
and complex conjugation `c : G` (`c * c = 1`), `classProjMinus` induces a `ℤ_[p]`-linear isomorphism
`ℤ_[p] ⊗[ℤ] Sel.Minus ∅ S' c ≃ₗ[ℤ_[p]] ℤ_[p] ⊗[ℤ] minusChars H S' n c`. -/
def selMinusEmptyTensorEquivMinusChars (p : ℕ) [New.ThePrime p] (hp : p ≠ 2)
    {H : Type*} [Field H] [NumberField H] {G : Type*} [Group G] [MulSemiringAction G H]
    (S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S']
    {n : ℕ} (hn0 : 0 < n) (hn : ∀ d : divisorsOff H S', n • d ∈ principalDivisors H S')
    (c : G) (hc : ∀ (φ : H →+* ℂ) (x : H), φ (c • x) = starRingEnd ℂ (φ x)) (hc2 : c * c = 1) :
    (ℤ_[p] ⊗[ℤ] Sel.Minus ∅ S' c) ≃ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ] minusChars H S' n c) := by
  let j : Sel.Minus ∅ S' c →+ minusChars H S' n c :=
    QuotientAddGroup.lift (Sel.plusRange ∅ S' c) (classProjMinus hn0 hn c hc hc2) (by
      rintro _ ⟨y, rfl⟩
      rw [AddMonoidHom.mem_ker]
      apply Subtype.ext
      change classProj hn0 hn c hc (y + c • y) = 0
      rw [map_add, classProj_conj hn0 hn c hc hc2, add_neg_cancel])
  refine padicIntTensorEquivOfTwoKill p hp j ?_ ?_
  · intro x hx
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hj0 : classProj hn0 hn c hc y = 0 := congrArg Subtype.val hx
    obtain ⟨φ, hφ⟩ := exists_sub_smul_eq_mk_comp_divP S' c hc y
    have hext0 : extChar (principalDivisors H S') hn φ = extChar (principalDivisors H S') hn 0 := by
      rw [← classProj_eq hn0 hn c hc y φ hφ, hj0]
      exact (AddMonoidHom.ext fun d ↦ by simp [extChar_apply]).symm
    have hmk0 : Sel.mk H ∅ S' (φ.comp (divP H S')) = 0 := by
      rw [(extChar_eq_iff_mk_eq hn0 hn φ 0).1 hext0]
      change Sel.mk H ∅ S' 0 = 0
      exact map_zero _
    have hcy : c • y = y := (sub_eq_zero.1 (hφ.trans hmk0)).symm
    have h2y : 2 • y ∈ Sel.plusRange ∅ S' c := ⟨y, by change y + c • y = 2 • y; rw [hcy, two_nsmul]⟩
    exact (QuotientAddGroup.eq_zero_iff (2 • y)).2 h2y
  · intro χ
    obtain ⟨y, hy⟩ := exists_classProj_eq hn0 hn c hc χ.1 χ.2.1
    refine ⟨QuotientAddGroup.mk y, Subtype.ext ?_⟩
    change classProj hn0 hn c hc y = (2 • χ).1
    rw [hy, χ.2.2, sub_neg_eq_add, ← two_nsmul]
    rfl

/-- **Exact `ℤ_[p]`-length of the odd `p`-adic minus Selmer module on the cyclotomic layer `H_b`
(`S₀ = ∅`, smoothing at `𝔮`):**
`Module.length ℤ_[p] (ℤ_[p] ⊗[ℤ] Sel.Minus ∅ (layerPlacesAbove p E b 𝔮) c) = ((Nat.card (minusPPart p (starRayClassAut b ...))).factorization p : ℕ∞)`. -/
theorem length_padicInt_tensor_selMinus_empty_layerField {p : ℕ} [New.ThePrime p] (hp : p ≠ 2)
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (b : ℕ) (𝔮 : New.FinPlace (maximalRealSubfield E)) :
    Module.length ℤ_[p] (ℤ_[p] ⊗[ℤ]
      Sel.Minus (G := primeStab (New.placesDividing (New.OddPart.layerField p E b) p)
          (New.OddPart.layerPlacesAbove p E b 𝔮))
        ∅ (New.OddPart.layerPlacesAbove p E b 𝔮)
        (New.OddPart.layerTwistAut b 𝔮 1 true)) =
      ((Nat.card (minusPPart p (New.OddPart.starRayClassAut (ℓ := p) (E := E) b
        (New.OddPart.empty_stable_twist b 1 true)
        (New.OddPart.layerPlacesAbove_stable_twist b 1 true 𝔮)))).factorization p : ℕ∞) := by
  have hp_prime : p.Prime := Fact.out
  let H := New.OddPart.layerField p E b
  let T := New.OddPart.layerPlacesAbove p E b 𝔮
  let G := primeStab (New.placesDividing H p) T
  let c : G := New.OddPart.layerTwistAut b 𝔮 1 true
  have hT_fin : T.Finite := New.OddPart.finite_layerPlacesAbove b 𝔮
  have hfin_cl : Finite (divisorsOff H T ⧸ principalDivisors H T) :=
    New.OddPart.finite_brumerStark_rayClassGroup hT_fin
  have hfin_id : Finite (New.IdeleRayClassGroup H ∅ T) := New.finite_ideleRayClassGroup hT_fin
  let n : ℕ := Nat.card (divisorsOff H T ⧸ principalDivisors H T)
  have hn0 : 0 < n := Nat.card_pos
  have hn : ∀ d : divisorsOff H T, n • d ∈ principalDivisors H T := fun d ↦
    (QuotientAddGroup.eq_zero_iff (n • d)).1 (card_nsmul_eq_zero' (x := (QuotientAddGroup.mk d :
      divisorsOff H T ⧸ principalDivisors H T)))
  have hc2 : c * c = 1 := New.OddPart.layerTwistAut_conj_mul_self b 𝔮
  have hc_emb : ∀ (φ : H →+* ℂ) (x : H), φ (c • x) = starRingEnd ℂ (φ x) :=
    fun φ x ↦ New.OddPart.layerField_embedding_conj b φ x
  -- Step 1: `ℤ_[p] ⊗ Sel.Minus ∅ T c ≃ₗ[ℤ_[p]] ℤ_[p] ⊗ minusChars H T n c`.
  rw [(selMinusEmptyTensorEquivMinusChars p hp T hn0 hn c hc_emb hc2).length_eq]
  -- Finiteness of `minusChars H T m c` for any `m > 0`.
  have hfin_mc (m : ℕ) [NeZero m] : Finite (minusChars H T m c) := by
    have _ : Finite ((divisorsOff H T ⧸ principalDivisors H T) →+ ZMod m) :=
      Finite.of_injective DFunLike.coe DFunLike.coe_injective
    let incl : minusChars H T m c → ((divisorsOff H T ⧸ principalDivisors H T) →+ ZMod m) :=
      fun χ ↦ QuotientAddGroup.lift (principalDivisors H T) χ.1
        (fun d hd ↦ AddMonoidHom.mem_ker.2 (χ.2.1 d hd))
    have hincl_inj : Function.Injective incl := fun χ₁ χ₂ h ↦ Subtype.ext (AddMonoidHom.ext fun d ↦
      DFunLike.congr_fun h (QuotientAddGroup.mk d))
    exact Finite.of_injective incl hincl_inj
  have _ : NeZero n := ⟨hn0.ne'⟩
  have : Finite (minusChars H T n c) := hfin_mc n
  rw [length_padicInt_tensor_finite p (minusChars H T n c)]
  -- Step 2: split `n = p ^ k * m` via CRT so `minusChars H T n c ≃ minusChars (p^k) × minusChars m`.
  let k := n.factorization p
  let m := n / p ^ k
  have hprod : p ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hm_pos : 0 < m := Nat.ordCompl_pos p hn0.ne'
  have hm_cop : Nat.Coprime p m := Nat.coprime_ordCompl hp_prime hn0.ne'
  have hcop : Nat.Coprime (p ^ k) m := hm_cop.pow_left k
  have _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp_prime.ne_zero⟩
  have _ : NeZero m := ⟨hm_pos.ne'⟩
  have : Finite (minusChars H T (p ^ k) c) := hfin_mc (p ^ k)
  have : Finite (minusChars H T m c) := hfin_mc m
  let eCRT : ZMod n ≃+ ZMod (p ^ k) × ZMod m :=
    (ZMod.ringEquivCongr hprod.symm).toAddEquiv.trans (ZMod.chineseRemainder hcop).toAddEquiv
  let eMC : minusChars H T n c ≃ minusChars H T (p ^ k) c × minusChars H T m c :=
    { toFun := fun χ ↦
        (⟨(AddMonoidHom.fst _ _).comp (eCRT.toAddMonoidHom.comp χ.1),
          ⟨fun d hd ↦ by change (eCRT (χ.1 d)).1 = 0; rw [χ.2.1 d hd, map_zero]; rfl,
           AddMonoidHom.ext fun d ↦ by
             change (eCRT (charAct T c χ.1 d)).1 = -((eCRT (χ.1 d)).1)
             rw [χ.2.2]; simp⟩⟩,
         ⟨(AddMonoidHom.snd _ _).comp (eCRT.toAddMonoidHom.comp χ.1),
          ⟨fun d hd ↦ by change (eCRT (χ.1 d)).2 = 0; rw [χ.2.1 d hd, map_zero]; rfl,
           AddMonoidHom.ext fun d ↦ by
             change (eCRT (charAct T c χ.1 d)).2 = -((eCRT (χ.1 d)).2)
             rw [χ.2.2]; simp⟩⟩)
      invFun := fun ⟨χ₁, χ₂⟩ ↦
        ⟨eCRT.symm.toAddMonoidHom.comp (χ₁.1.prod χ₂.1),
         ⟨fun d hd ↦ by
            change eCRT.symm (χ₁.1 d, χ₂.1 d) = 0
            rw [χ₁.2.1 d hd, χ₂.2.1 d hd]; exact map_zero eCRT.symm,
          AddMonoidHom.ext fun d ↦ by
            change eCRT.symm (charAct T c χ₁.1 d, charAct T c χ₂.1 d) =
              -(eCRT.symm (χ₁.1 d, χ₂.1 d))
            rw [χ₁.2.2, χ₂.2.2]
            change eCRT.symm (-(χ₁.1 d, χ₂.1 d)) = _
            exact map_neg eCRT.symm _⟩⟩
      left_inv := fun χ ↦ Subtype.ext (AddMonoidHom.ext fun d ↦ by
        change eCRT.symm ((eCRT (χ.1 d)).1, (eCRT (χ.1 d)).2) = χ.1 d
        exact eCRT.symm_apply_apply (χ.1 d))
      right_inv := fun ⟨χ₁, χ₂⟩ ↦ Prod.ext
        (Subtype.ext (AddMonoidHom.ext fun d ↦ by
          change (eCRT (eCRT.symm (χ₁.1 d, χ₂.1 d))).1 = χ₁.1 d
          rw [eCRT.apply_symm_apply]))
        (Subtype.ext (AddMonoidHom.ext fun d ↦ by
          change (eCRT (eCRT.symm (χ₁.1 d, χ₂.1 d))).2 = χ₂.1 d
          rw [eCRT.apply_symm_apply])) }
  -- The `m`-part has cardinality coprime to `p`.
  have hm_fac : (Nat.card (minusChars H T m c)).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdvd
    obtain ⟨χ, hord⟩ := exists_prime_addOrderOf_dvd_card' (G := minusChars H T m c) p hdvd
    have hkill_m : m • χ = 0 := by
      apply Subtype.ext; apply AddMonoidHom.ext; intro d
      change m • (χ.1 d) = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have hp_dvd_m : p ∣ m := hord ▸ addOrderOf_dvd_of_nsmul_eq_zero hkill_m
    exact hp_prime.not_dvd_one (hm_cop ▸ Nat.dvd_gcd dvd_rfl hp_dvd_m)
  -- The `p ^ k`-part has cardinality equal to `Nat.card (minusPPart p (starRayClassAut b ...))`.
  have hpk_card : Nat.card (minusChars H T (p ^ k) c) =
      Nat.card (minusPPart p (New.OddPart.starRayClassAut (ℓ := p) (E := E) b
        (New.OddPart.empty_stable_twist b 1 true)
        (New.OddPart.layerPlacesAbove_stable_twist b 1 true 𝔮))) := by
    let eR := New.OddPart.ideleRayClassGroupEmptyEquivBrumerStark hT_fin
    let eCoeff := New.OddPart.SelmerLayer.boundedCoeff p k
    let cRay := New.OddPart.starRayClassAut (ℓ := p) (E := E) b
      (New.OddPart.empty_stable_twist b 1 true)
      (New.OddPart.layerPlacesAbove_stable_twist b 1 true 𝔮)
    have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_left hc2
    have hdiv_c (d : divisorsOff H T) :
        New.OddPart.SelmerLayer.divisorToRay (divOffAct T c⁻¹ d) =
          cRay.toAdditive (New.OddPart.SelmerLayer.divisorToRay d) := by
      rw [hcinv]
      exact New.OddPart.divisorToRay_twist b 𝔮 1 true d
    let liftχ (χ : minusChars H T (p ^ k) c) :
        (divisorsOff H T ⧸ principalDivisors H T) →+ ZMod (p ^ k) :=
      QuotientAddGroup.lift (principalDivisors H T) χ.1
        (fun d hd ↦ AddMonoidHom.mem_ker.2 (χ.2.1 d hd))
    have hlift_ray (χ : minusChars H T (p ^ k) c) (d : divisorsOff H T) :
        liftχ χ (eR (New.OddPart.SelmerLayer.divisorToRay d)) = χ.1 d := by
      change QuotientAddGroup.lift _ χ.1 _ (eR (eR.symm (QuotientAddGroup.mk d))) = χ.1 d
      rw [eR.apply_symm_apply]; rfl
    let eDual : minusChars H T (p ^ k) c ≃
        {ψ : Additive (New.IdeleRayClassGroup H ∅ T) →+ (Unit → New.QuotSpan ((p : ℤ_[p]) ^ k)) |
          ∀ x, ψ (cRay.toAdditive x) = -ψ x} :=
      { toFun := fun χ ↦
          ⟨eCoeff.symm.toAddMonoidHom.comp ((liftχ χ).comp eR.toAddMonoidHom),
           fun x ↦ by
             obtain ⟨d, rfl⟩ := New.OddPart.SelmerLayer.divisorToRay_surjective (b := b) (𝔮 := 𝔮) x
             rw [← hdiv_c d]
             change eCoeff.symm (liftχ χ (eR (New.OddPart.SelmerLayer.divisorToRay (divOffAct T c⁻¹ d)))) =
               -(eCoeff.symm (liftχ χ (eR (New.OddPart.SelmerLayer.divisorToRay d))))
             rw [hlift_ray, hlift_ray]
             have hchar : χ.1 (divOffAct T c⁻¹ d) = -(χ.1 d) := DFunLike.congr_fun χ.2.2 d
             rw [hchar, map_neg]⟩
        invFun := fun ⟨ψ, hψ⟩ ↦
          ⟨eCoeff.toAddMonoidHom.comp (ψ.comp New.OddPart.SelmerLayer.divisorToRay),
           ⟨fun d hd ↦ by
              change eCoeff (ψ (New.OddPart.SelmerLayer.divisorToRay d)) = 0
              rw [New.OddPart.SelmerLayer.divisorToRay_zero hd, map_zero, map_zero],
            AddMonoidHom.ext fun d ↦ by
              change eCoeff (ψ (New.OddPart.SelmerLayer.divisorToRay (divOffAct T c⁻¹ d))) =
                -(eCoeff (ψ (New.OddPart.SelmerLayer.divisorToRay d)))
              rw [hdiv_c d, hψ, map_neg]⟩⟩
        left_inv := fun χ ↦ Subtype.ext (AddMonoidHom.ext fun d ↦ by
          change eCoeff (eCoeff.symm (liftχ χ (eR (New.OddPart.SelmerLayer.divisorToRay d)))) = χ.1 d
          rw [hlift_ray, eCoeff.apply_symm_apply])
        right_inv := fun ⟨ψ, _⟩ ↦ Subtype.ext (AddMonoidHom.ext fun x ↦ by
          obtain ⟨d, rfl⟩ := New.OddPart.SelmerLayer.divisorToRay_surjective (b := b) (𝔮 := 𝔮) x
          change eCoeff.symm (liftχ ⟨eCoeff.toAddMonoidHom.comp (ψ.comp New.OddPart.SelmerLayer.divisorToRay), _⟩
            (eR (New.OddPart.SelmerLayer.divisorToRay d))) = ψ (New.OddPart.SelmerLayer.divisorToRay d)
          rw [hlift_ray]
          exact eCoeff.symm_apply_apply _) }
    rw [Nat.card_congr eDual]
    have hstar_T : ∀ w, w ∈ T ↔ star w ∈ T := fun w ↦ by
      have h1 := New.OddPart.layerPlacesAbove_stable_twist (ℓ := p) (E := E) b 1 true 𝔮 w
      have hcomap : w.comap (New.OddPart.twistAutLayerField b 1 true).toRingHom = star w :=
        HeightOneSpectrum.ext (by
          ext x
          change RingOfIntegers.mapRingHom (New.OddPart.twistAutLayerField b 1 true).toRingHom x ∈
              w.asIdeal ↔ star x ∈ w.asIdeal
          have hx : RingOfIntegers.mapRingHom (New.OddPart.twistAutLayerField b 1 true).toRingHom x =
              star x :=
            Subtype.ext ((New.OddPart.twistAutLayerField_star b x.1).trans
              (New.coe_star_ringOfIntegers x).symm)
          rw [hx])
      rwa [hcomap] at h1
    have hcRay_inv : ∀ x, cRay (cRay x) = x := fun x ↦ by
      change New.OddPart.starRayClassAut (ℓ := p) (E := E) b _ _
        (New.OddPart.starRayClassAut (ℓ := p) (E := E) b _ _ x) = x
      rw [starRayClassAut_eq_starIdeleRayEquiv b _ hstar_T]
      exact starIdeleRayEquiv_involutive hstar_T x
    have hk_eq : (Nat.card (New.IdeleRayClassGroup H ∅ T)).factorization p ≤ k := by
      have hcard_eq : Nat.card (New.IdeleRayClassGroup H ∅ T) = n := by
        rw [← Nat.card_congr Additive.toMul, Nat.card_congr eR.toEquiv]
      rw [hcard_eq]
    exact card_antiInvHom_quotSpan_eq_card_minusPPart hp cRay hcRay_inv hk_eq
  rw [Nat.card_congr eMC, Nat.card_prod,
    Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', Finsupp.add_apply, hm_fac, add_zero,
    hpk_card]

/-- **Exact `ℤ_[p]`-length of the odd `p`-adic minus Selmer module with ANY `c`-fixed depletion `S₀`:**
for every odd prime `p ≠ 2`, CM field `E`, layer `b`, smoothing prime `𝔮`, and `G`-stable set `S₀`
of `c`-fixed places (`∀ w ∈ S₀, primeAct c⁻¹ w = w`, covering both `S₀ = ∅` and `c`-fixed primes
above `p`), `Module.length ℤ_[p] (ℤ_[p] ⊗[ℤ] Sel.Minus S₀ T c)` equals
`((Nat.card (minusPPart p (starRayClassAut b ...))).factorization p : ℕ∞)`. -/
theorem length_padicInt_tensor_selMinus_fixed_layerField {p : ℕ} [New.ThePrime p] (hp : p ≠ 2)
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (b : ℕ) (𝔮 : New.FinPlace (maximalRealSubfield E))
    (S₀ : Set (HeightOneSpectrum (𝓞 (New.OddPart.layerField p E b))))
    [StablePrimes (primeStab (New.placesDividing (New.OddPart.layerField p E b) p)
      (New.OddPart.layerPlacesAbove p E b 𝔮)) S₀]
    (hfix : ∀ w ∈ S₀, primeAct (New.OddPart.layerTwistAut b 𝔮 1 true)⁻¹ w = w) :
    Module.length ℤ_[p] (ℤ_[p] ⊗[ℤ]
      Sel.Minus (G := primeStab (New.placesDividing (New.OddPart.layerField p E b) p)
          (New.OddPart.layerPlacesAbove p E b 𝔮))
        S₀ (New.OddPart.layerPlacesAbove p E b 𝔮)
        (New.OddPart.layerTwistAut b 𝔮 1 true)) =
      ((Nat.card (minusPPart p (New.OddPart.starRayClassAut (ℓ := p) (E := E) b
        (New.OddPart.empty_stable_twist b 1 true)
        (New.OddPart.layerPlacesAbove_stable_twist b 1 true 𝔮)))).factorization p : ℕ∞) := by
  rw [(selMinusShrinkFixedEquiv p hp S₀ (New.OddPart.layerPlacesAbove p E b 𝔮)
    (New.OddPart.layerTwistAut b 𝔮 1 true) hfix).length_eq]
  exact length_padicInt_tensor_selMinus_empty_layerField hp b 𝔮

/-- **Odd-`p` analytic class number formula with ANY `c ∈ D_v` depletion `B_F`:**
for every odd prime `p ≠ 2`, CM field `E`, layer `b`, `IsRelSymbol p E η`, smoothing prime `𝔮` with
`η 𝔮 ≠ 0` and residue characteristic `> [E⁺ : ℚ] + 1`, and ANY finite set `B_F` of finite places of
`E⁺` with `c ∈ decomp(v)` (including `B_F = ∅` and `B_F = {v ∣ p | c ∈ D_v}`):
if `n : ℕ` equals the complex norm of the `B_F`-depleted, `𝔮`-smoothed product of odd `L(0, ψ)`,
then `n ≠ 0` and `n.factorization p = (Nat.card (minusPPart p (starRayClassAut b ...))).factorization p`. -/
theorem factorization_smoothed_depleted_odd_L_zero_layerField_eq {p : ℕ} [New.ThePrime p]
    (hp : p ≠ 2) {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (b : ℕ) (𝔮 : New.FinPlace (maximalRealSubfield E))
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : New.OddPart.IsRelSymbol p E η) (hη𝔮 : η 𝔮.asIdeal ≠ 0)
    (hq_char : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)
    (B_F : Finset (New.FinPlace (maximalRealSubfield E)))
    (hB_F : ∀ v ∈ B_F,
      layerPlusConj p E b ∈
        (New.decompGroup Gal(New.Ω / maximalRealSubfield E) (New.placeOver v)).map
          (QuotientGroup.mk' (layerPlusSubgroup p E b).toSubgroup))
    {n : ℕ}
    (hn :
      let U := layerPlusSubgroup p E b
      let c := layerPlusConj p E b
      let _ : Finite (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) :=
        U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
      let _ : Fintype ((Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →*
          Multiplicative New.QZ) := Fintype.ofFinite _
      ‖∏ ψ ∈ Finset.univ.filter
          (fun ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦
            ψ c ≠ 1),
          ((∏ v ∈ B_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
           (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) 𝔮.asIdeal * (𝔮.q : ℂ)) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ = (n : ℝ)) :
    n ≠ 0 ∧ n.factorization p =
      (Nat.card (minusPPart p (New.OddPart.starRayClassAut (ℓ := p) (E := E) b
        (New.OddPart.empty_stable_twist b 1 true)
        (New.OddPart.layerPlacesAbove_stable_twist b 1 true 𝔮)))).factorization p := by
  have hp_prime : p.Prime := Fact.out
  let base := maximalRealSubfield E
  let H := New.OddPart.layerField p E b
  let U := layerPlusSubgroup p E b
  let c := layerPlusConj p E b
  let _ : Algebra base H := New.OddPart.RitterWeiss.Tate.layerBaseAlgebra b
  have := IsScalarTower.of_algebraMap_eq (R := base) (S := H) (A := New.Ω) fun _ ↦ rfl
  have := IsScalarTower.of_algebraMap_eq (R := base) (S := maximalRealSubfield H) (A := H) fun _ ↦ rfl
  have := New.OddPart.RitterWeiss.Tate.isGalois_layer_over_real (ℓ := p) (E := E) b
  let _ : Finite (Gal(New.Ω / base) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
  let _ : Fintype ((Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
  -- Step 1: evaluate the `B_F`-depletion product as `2 ^ N_dep`.
  let N_dep : ℕ := ∑ v ∈ B_F,
    {w : New.FinPlace H | w.below base = v ∧ w.asIdeal.ramificationIdx (𝓞 (maximalRealSubfield H)) = 1}.ncard
  have hdepl_prod :
      (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
        ∏ v ∈ B_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) =
      (2 : ℂ) ^ N_dep := by
    rw [Finset.prod_comm]
    have hterm (v : New.FinPlace base) (hv : v ∈ B_F) :=
      prod_odd_depletion_eq_two_pow_of_mem_decomp (F₀ := base) (H := H) U
        (layerPlusConj_mul_self b) (layerPlusConj_ne_one b)
        (layerPlusMaxRealSubgroup p E b) rfl (hB_F v hv)
    rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum]
  -- Step 2: combine `hn` with `smoothed_prod_odd_artinHeckeL_zero_mul_eq`.
  have hunr : ∀ v ∈ ({𝔮} : Finset (New.FinPlace base)),
      New.inertiaGroup Gal(New.Ω / base) (New.placeOver v) ≤ U.toSubgroup := by
    intro v hv
    rw [Finset.mem_singleton.1 hv]
    exact (layerPlusHom_frob_eq_of_relSymbol hη b (v := 𝔮) hη𝔮).1
  obtain ⟨w_T, wp_T, hbelow_T, hsmooth_L⟩ :=
    smoothed_prod_odd_artinHeckeL_zero_mul_eq (F := base) (H := H) U c
      (layerPlusMaxRealSubgroup p E b) rfl {𝔮} hunr
  have hsplit_norm :
      (n : ℝ) = (2 : ℝ) ^ N_dep *
        ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ((∏ v ∈ ({𝔮} : Finset (New.FinPlace base)),
              (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ := by
    rw [← hn]
    have hprod_split :
        (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ((∏ v ∈ B_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
           (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) 𝔮.asIdeal * (𝔮.q : ℂ)) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)) =
        (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ∏ v ∈ B_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
        (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ((∏ v ∈ ({𝔮} : Finset (New.FinPlace base)),
              (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ψ _ ↦ ?_
      simp [mul_assoc]
    rw [hprod_split, norm_mul, hdepl_prod, norm_pow, Complex.norm_ofNat]
  -- Evaluate the smoothing factors at `H⁺` and `H` (for the singleton `{𝔮}`).
  have hq_ringEquiv {K : Type} [Field K] [NumberField K] (w : New.FinPlace K) (σ : K ≃+* K) :
      (w.comap σ.toRingHom).q = w.q := by
    let eO : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv σ
    have hmap : w.asIdeal = (w.comap σ.toRingHom).asIdeal.map eO.toRingHom := by
      ext x
      rw [Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective]
      constructor
      · intro hx
        refine ⟨eO.symm x, ?_, eO.apply_symm_apply x⟩
        change eO (eO.symm x) ∈ w.asIdeal
        rw [eO.apply_symm_apply]
        exact hx
      · rintro ⟨y, hy, rfl⟩; exact hy
    rw [New.FinPlace.q, New.FinPlace.q, Ideal.absNorm_apply, Ideal.absNorm_apply,
      Submodule.cardQuot_apply, Submodule.cardQuot_apply]
    exact Nat.card_congr (Ideal.quotientEquiv _ _ eO hmap).toEquiv
  let T_H := New.OddPart.layerPlacesAbove p E b 𝔮
  have hTH_fin : T_H.Finite := New.OddPart.finite_layerPlacesAbove b 𝔮
  have hTH_below : ∀ w : New.FinPlace H, w ∈ T_H ↔ w.below base = 𝔮 := fun w ↦ by
    change (w.below E).below base = 𝔮 ↔ w.below base = 𝔮
    have h2 : w.below base = (w.below E).below base := by
      apply HeightOneSpectrum.ext; ext x
      change RingOfIntegers.mapRingHom (algebraMap base H) x ∈ w.asIdeal ↔
        RingOfIntegers.mapRingHom (algebraMap E H)
          (RingOfIntegers.mapRingHom (algebraMap base E) x) ∈ w.asIdeal
      have hx : RingOfIntegers.mapRingHom (algebraMap base H) x =
          RingOfIntegers.mapRingHom (algebraMap E H)
            (RingOfIntegers.mapRingHom (algebraMap base E) x) := Subtype.ext rfl
      rw [hx]
    rw [h2]
  have hTH_set : {u : New.FinPlace H | u.below base = 𝔮} = T_H := by
    ext w; exact (hTH_below w).symm
  let π : New.FinPlace H → New.FinPlace (maximalRealSubfield H) :=
    New.FinPlace.below (maximalRealSubfield H)
  have hTp_set : {u : New.FinPlace (maximalRealSubfield H) | u.below base = 𝔮} = π '' T_H := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hu
      obtain ⟨w, hw⟩ := New.FinPlace.comap_surjective (algebraMap (maximalRealSubfield H) H) u
      refine ⟨w, (hTH_below w).2 ?_, hw⟩
      have hb : w.below base = (π w).below base := by
        apply HeightOneSpectrum.ext; ext x
        change algebraMap (𝓞 base) (𝓞 H) x ∈ w.asIdeal ↔
          algebraMap (𝓞 (maximalRealSubfield H)) (𝓞 H)
            (algebraMap (𝓞 base) (𝓞 (maximalRealSubfield H)) x) ∈ w.asIdeal
        rw [← IsScalarTower.algebraMap_apply (𝓞 base) (𝓞 (maximalRealSubfield H)) (𝓞 H)]
      change π w = u at hw
      rw [hb, hw, hu]
    · rintro ⟨w, hw, rfl⟩
      have hb : (π w).below base = w.below base := by
        apply HeightOneSpectrum.ext; ext x
        change algebraMap (𝓞 (maximalRealSubfield H)) (𝓞 H)
            (algebraMap (𝓞 base) (𝓞 (maximalRealSubfield H)) x) ∈ w.asIdeal ↔
          algebraMap (𝓞 base) (𝓞 H) x ∈ w.asIdeal
        rw [← IsScalarTower.algebraMap_apply (𝓞 base) (𝓞 (maximalRealSubfield H)) (𝓞 H)]
      rw [hb]; exact (hTH_below w).1 hw
  let Tplus : Finset (New.FinPlace (maximalRealSubfield H)) := (hTH_fin.image π).toFinset
  have hnorm_p : ‖∏ v ∈ ({𝔮} : Finset (New.FinPlace base)),
      (1 - (v.q : ℂ) ^ (wp_T v).asIdeal.inertiaDeg (𝓞 base)) ^
        {u : New.FinPlace (maximalRealSubfield H) | u.below base = v}.ncard‖ =
      ((∏ u ∈ Tplus, (u.q - 1) : ℕ) : ℝ) := by
    rw [Finset.prod_singleton, norm_pow]
    have hqu (u : New.FinPlace (maximalRealSubfield H)) (hu : u ∈ Tplus) :
        u.q = 𝔮.q ^ (wp_T 𝔮).asIdeal.inertiaDeg (𝓞 base) := by
      have hu' : u.below base = 𝔮 := by
        have hmem : u ∈ π '' T_H := (Set.Finite.mem_toFinset _).1 hu
        rwa [← hTp_set] at hmem
      obtain ⟨σ, hσ⟩ := New.FinPlace.exists_gal_comap_eq (K := base) (L := maximalRealSubfield H)
        ((hbelow_T 𝔮 (Finset.mem_singleton_self 𝔮)).2.trans hu'.symm)
      have h1 : u.q = (wp_T 𝔮).q := by rw [← hσ]; exact hq_ringEquiv (wp_T 𝔮) σ.toRingEquiv
      rw [h1, q_eq_pow_inertiaDeg_below (F := base) (wp_T 𝔮),
        (hbelow_T 𝔮 (Finset.mem_singleton_self 𝔮)).2]
    have hcard_p : Tplus.card = {u : New.FinPlace (maximalRealSubfield H) | u.below base = 𝔮}.ncard := by
      rw [hTp_set, ← Set.ncard_coe_finset]; simp [Tplus]
    have hq_ge : 1 ≤ 𝔮.q ^ (wp_T 𝔮).asIdeal.inertiaDeg (𝓞 base) :=
      Nat.one_le_pow _ _ (Nat.pos_of_ne_zero 𝔮.q_ne_zero)
    rw [Finset.prod_congr rfl fun u hu ↦ by rw [hqu u hu], Finset.prod_const, hcard_p, Nat.cast_pow]
    congr 1
    have hcast : (1 : ℂ) - (𝔮.q : ℂ) ^ (wp_T 𝔮).asIdeal.inertiaDeg (𝓞 base) =
        Complex.ofReal ((1 : ℝ) - ((𝔮.q ^ (wp_T 𝔮).asIdeal.inertiaDeg (𝓞 base) : ℕ) : ℝ)) := by
      simp [Complex.ofReal_sub]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hq_ge)), Nat.cast_sub hq_ge, Nat.cast_one]
  have hnorm_H : ‖∏ v ∈ ({𝔮} : Finset (New.FinPlace base)),
      (1 - (v.q : ℂ) ^ (w_T v).asIdeal.inertiaDeg (𝓞 base)) ^
        {u : New.FinPlace H | u.below base = v}.ncard‖ =
      ((∏ w ∈ hTH_fin.toFinset, (w.q - 1) : ℕ) : ℝ) := by
    rw [Finset.prod_singleton, norm_pow]
    have hqw (w : New.FinPlace H) (hw : w ∈ hTH_fin.toFinset) :
        w.q = 𝔮.q ^ (w_T 𝔮).asIdeal.inertiaDeg (𝓞 base) := by
      have hw' : w.below base = 𝔮 := (hTH_below w).1 ((Set.Finite.mem_toFinset _).1 hw)
      obtain ⟨σ, hσ⟩ := New.FinPlace.exists_gal_comap_eq (K := base) (L := H)
        ((hbelow_T 𝔮 (Finset.mem_singleton_self 𝔮)).1.trans hw'.symm)
      have h1 : w.q = (w_T 𝔮).q := by rw [← hσ]; exact hq_ringEquiv (w_T 𝔮) σ.toRingEquiv
      rw [h1, q_eq_pow_inertiaDeg_below (F := base) (w_T 𝔮),
        (hbelow_T 𝔮 (Finset.mem_singleton_self 𝔮)).1]
    have hcard_H : hTH_fin.toFinset.card = {u : New.FinPlace H | u.below base = 𝔮}.ncard := by
      rw [hTH_set, ← Set.ncard_coe_finset]; simp
    have hq_ge : 1 ≤ 𝔮.q ^ (w_T 𝔮).asIdeal.inertiaDeg (𝓞 base) :=
      Nat.one_le_pow _ _ (Nat.pos_of_ne_zero 𝔮.q_ne_zero)
    rw [Finset.prod_congr rfl fun w hw ↦ by rw [hqw w hw], Finset.prod_const, hcard_H, Nat.cast_pow]
    congr 1
    have hcast : (1 : ℂ) - (𝔮.q : ℂ) ^ (w_T 𝔮).asIdeal.inertiaDeg (𝓞 base) =
        Complex.ofReal ((1 : ℝ) - ((𝔮.q ^ (w_T 𝔮).asIdeal.inertiaDeg (𝓞 base) : ℕ) : ℝ)) := by
      simp [Complex.ofReal_sub]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hq_ge)), Nat.cast_sub hq_ge, Nat.cast_one]
  have hnorm_sm := congrArg (fun z : ℂ ↦ ‖z‖) hsmooth_L
  rw [norm_mul, norm_mul, Complex.norm_real, hnorm_p, hnorm_H] at hnorm_sm
  have hnonneg : 0 ≤ (2 : ℝ) ^ Module.finrank ℚ (maximalRealSubfield H) *
      (relativeClassNumber H : ℝ) /
      ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ)) := by positivity
  rw [Real.norm_of_nonneg hnonneg] at hnorm_sm
  have hQ0 : (hasseUnitIndex H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hasseUnitIndex_pos H).ne'
  have hw0 : (NumberField.Units.torsionOrder H : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (NumberField.Units.torsionOrder_ne_zero H)
  have hnat_real :
      ((n * (hasseUnitIndex H * NumberField.Units.torsionOrder H) *
        ∏ u ∈ Tplus, (u.q - 1) : ℕ) : ℝ) =
      (((2 ^ (N_dep + Module.finrank ℚ (maximalRealSubfield H)) * relativeClassNumber H) *
        ∏ w ∈ hTH_fin.toFinset, (w.q - 1) : ℕ) : ℝ) := by
    have hmul := congrArg
      (fun r : ℝ ↦ r * ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ)))
      hnorm_sm
    push_cast
    rw [hsplit_norm]
    field_simp [hQ0, hw0] at hmul
    rw [Nat.cast_prod, Nat.cast_prod] at hmul
    rw [pow_add]
    linear_combination (2 : ℝ) ^ N_dep * hmul
  have hnat : n * (hasseUnitIndex H * NumberField.Units.torsionOrder H) *
      ∏ u ∈ Tplus, (u.q - 1) =
      (2 ^ (N_dep + Module.finrank ℚ (maximalRealSubfield H)) * relativeClassNumber H) *
        ∏ w ∈ hTH_fin.toFinset, (w.q - 1) :=
    Nat.cast_injective hnat_real
  -- Step 3: take `p`-parts of both sides and match with `card_minusPPart_ideleRayClassGroup_mul`.
  have hTp_ne : (∏ u ∈ Tplus, (u.q - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun u _ ↦ Nat.sub_ne_zero_of_lt u.one_lt_q
  have hTH_ne : (∏ w ∈ hTH_fin.toFinset, (w.q - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun w _ ↦ Nat.sub_ne_zero_of_lt w.one_lt_q
  have h2d_ne : 2 ^ (N_dep + Module.finrank ℚ (maximalRealSubfield H)) ≠ 0 := pow_ne_zero _ (by decide)
  have hrel_ne : relativeClassNumber H ≠ 0 := (relativeClassNumber_pos H).ne'
  have hrhs_ne : (2 ^ (N_dep + Module.finrank ℚ (maximalRealSubfield H)) * relativeClassNumber H) *
      ∏ w ∈ hTH_fin.toFinset, (w.q - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2d_ne hrel_ne) hTH_ne
  have hn_ne : n ≠ 0 := fun h0 ↦ hrhs_ne (by rw [← hnat, h0, zero_mul, zero_mul])
  refine ⟨hn_ne, ?_⟩
  have hQw_ne : hasseUnitIndex H * NumberField.Units.torsionOrder H ≠ 0 :=
    mul_ne_zero (hasseUnitIndex_pos H).ne' (NumberField.Units.torsionOrder_ne_zero H)
  have h2_fac : (2 : ℕ).factorization p = 0 := by
    rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, ite_eq_right hp.symm]
  have h2d_fac : (2 ^ (N_dep + Module.finrank ℚ (maximalRealSubfield H))).factorization p = 0 := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, _root_.smul_eq_mul, h2_fac, mul_zero]
  have hQ_fac : (hasseUnitIndex H).factorization p = 0 := by
    rcases hasseUnitIndex_eq_one_or_two H with h1 | h2
    · simp [h1]
    · rw [h2]; exact h2_fac
  have hfac := congrArg (fun m : ℕ ↦ p ^ m.factorization p) hnat
  rw [Nat.factorization_mul (mul_ne_zero hn_ne hQw_ne) hTp_ne,
    Nat.factorization_mul hn_ne hQw_ne,
    Nat.factorization_mul (hasseUnitIndex_pos H).ne' (NumberField.Units.torsionOrder_ne_zero H),
    Nat.factorization_mul (mul_ne_zero h2d_ne hrel_ne) hTH_ne,
    Nat.factorization_mul h2d_ne hrel_ne] at hfac
  simp only [Finsupp.add_apply, hQ_fac, zero_add] at hfac
  rw [h2d_fac, zero_add, pow_add, pow_add, pow_add] at hfac
  have hpow_prod {ι : Type} (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
      p ^ (∏ i ∈ s, f i).factorization p = ∏ i ∈ s, p ^ (f i).factorization p := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t hat ih =>
      rw [Finset.prod_cons, Finset.prod_cons,
        Nat.factorization_mul (hf a (Finset.mem_cons_self a t))
          (Finset.prod_ne_zero_iff.2 fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
        Finsupp.add_apply, pow_add, ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]
  have hpow_Tp := hpow_prod Tplus (fun u : New.FinPlace (maximalRealSubfield H) ↦ u.q - 1)
    (fun (u : New.FinPlace (maximalRealSubfield H)) _ ↦ Nat.sub_ne_zero_of_lt u.one_lt_q)
  have hpow_TH := hpow_prod hTH_fin.toFinset (fun w : New.FinPlace H ↦ w.q - 1)
    (fun (w : New.FinPlace H) _ ↦ Nat.sub_ne_zero_of_lt w.one_lt_q)
  rw [hpow_Tp, hpow_TH] at hfac
  -- Match `T_H = layerPlacesAbove p E b 𝔮` with `{w | w.below H⁺ ∈ Tplus}`.
  have hTH_eq : {w : New.FinPlace H | w.below (maximalRealSubfield H) ∈ Tplus} = T_H := by
    ext w
    simp only [Tplus, Set.mem_ofPred_eq, Set.Finite.mem_toFinset]
    change π w ∈ π '' T_H ↔ w ∈ T_H
    rw [← hTp_set, hTH_below w]
    change (π w).below base = 𝔮 ↔ w.below base = 𝔮
    have h1 : (π w).below base = w.below base := by
      apply HeightOneSpectrum.ext; ext x
      change algebraMap (𝓞 (maximalRealSubfield H)) (𝓞 H)
          (algebraMap (𝓞 base) (𝓞 (maximalRealSubfield H)) x) ∈ w.asIdeal ↔
        algebraMap (𝓞 base) (𝓞 H) x ∈ w.asIdeal
      rw [← IsScalarTower.algebraMap_apply (𝓞 base) (𝓞 (maximalRealSubfield H)) (𝓞 H)]
    rw [h1]
  have hsmooth_card := card_minusPPart_ideleRayClassGroup_mul (H := H) p hp Tplus
    (fun u hu hfin ↦ smoothIntUnits_layerField_torsionFree b hη hη𝔮 hq_char u (by rwa [hTH_eq] at hu) hfin)
  rw [card_classGroupMinusPPart H p hp] at hsmooth_card
  have hfin_eq : hTH_fin.toFinset =
      (by
        have heq : {w : New.FinPlace H | w.below (maximalRealSubfield H) ∈ Tplus} =
            ⋃ v ∈ (Tplus : Set (New.FinPlace (maximalRealSubfield H))),
              {w : New.FinPlace H | w.below (maximalRealSubfield H) = v} := by
          ext w; simp
        rw [heq]
        exact Tplus.finite_toSet.biUnion fun v _ ↦ finite_placesAbove_maximalRealSubfield v :
          {w : New.FinPlace H | w.below (maximalRealSubfield H) ∈ Tplus}.Finite).toFinset := by
    ext w
    simp only [Set.Finite.mem_toFinset]
    exact (Set.ext_iff.1 hTH_eq w).symm
  rw [← hfin_eq] at hsmooth_card
  have hstar_T : ∀ w, w ∈ T_H ↔ star w ∈ T_H := fun w ↦ by
    have h1 := New.OddPart.layerPlacesAbove_stable_twist (ℓ := p) (E := E) b 1 true 𝔮 w
    have hcomap : w.comap (New.OddPart.twistAutLayerField b 1 true).toRingHom = star w :=
      HeightOneSpectrum.ext (by
        ext x
        change RingOfIntegers.mapRingHom (New.OddPart.twistAutLayerField b 1 true).toRingHom x ∈
            w.asIdeal ↔ star x ∈ w.asIdeal
        have hx : RingOfIntegers.mapRingHom (New.OddPart.twistAutLayerField b 1 true).toRingHom x =
            star x :=
          Subtype.ext ((New.OddPart.twistAutLayerField_star b x.1).trans
            (New.coe_star_ringOfIntegers x).symm)
        rw [hx])
    rwa [hcomap] at h1
  have hcard_eq : Nat.card (minusPPart p (New.OddPart.starRayClassAut (ℓ := p) (E := E) b
      (New.OddPart.empty_stable_twist b 1 true)
      (New.OddPart.layerPlacesAbove_stable_twist b 1 true 𝔮))) =
      Nat.card (minusPPart p (starIdeleRayEquiv H {w | w.below (maximalRealSubfield H) ∈ Tplus}
        (fun w ↦ by simp [below_maximalRealSubfield_star]))) := by
    rw [starRayClassAut_eq_starIdeleRayEquiv b _ hstar_T]
    have h_aux : ∀ (S : Set (New.FinPlace H)) (hS : S = T_H) (hS_star : ∀ w, w ∈ S ↔ star w ∈ S),
        Nat.card (minusPPart p (starIdeleRayEquiv H T_H hstar_T)) =
          Nat.card (minusPPart p (starIdeleRayEquiv H S hS_star)) := by
      rintro S rfl hS_star; rfl
    exact h_aux _ hTH_eq _
  rw [← hcard_eq] at hsmooth_card
  have hpow_eq : p ^ n.factorization p =
      Nat.card (minusPPart p (New.OddPart.starRayClassAut (ℓ := p) (E := E) b
        (New.OddPart.empty_stable_twist b 1 true)
        (New.OddPart.layerPlacesAbove_stable_twist b 1 true 𝔮))) := by
    have hpos : 0 < p ^ (NumberField.Units.torsionOrder H).factorization p *
        ∏ u ∈ Tplus, p ^ (u.q - 1).factorization p :=
      Nat.mul_pos (pow_pos hp_prime.pos _) (Finset.prod_pos fun _ _ ↦ pow_pos hp_prime.pos _)
    exact Nat.eq_of_mul_eq_mul_right hpos (by rw [← mul_assoc, hfac, ← hsmooth_card, mul_assoc])
  rw [← hpow_eq, Nat.Prime.factorization_pow hp_prime, Finsupp.single_eq_same]

private lemma odd_length_det_and_theta_eq {p : ℕ} [New.ThePrime p] (hp : p ≠ 2)
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (b : ℕ) (𝔮 : New.FinPlace (maximalRealSubfield E))
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : New.OddPart.IsRelSymbol p E η) (hη𝔮 : η 𝔮.asIdeal ≠ 0)
    (hq_char : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)
    (B_F : Finset (New.FinPlace (maximalRealSubfield E)))
    (hB_F : ∀ v ∈ B_F,
      layerPlusConj p E b ∈
        (New.decompGroup Gal(New.Ω / maximalRealSubfield E) (New.placeOver v)).map
          (QuotientGroup.mk' (layerPlusSubgroup p E b).toSubgroup))
    (S₀ : Set (HeightOneSpectrum (𝓞 (New.OddPart.layerField p E b))))
    [StablePrimes (primeStab (New.placesDividing (New.OddPart.layerField p E b) p)
      (New.OddPart.layerPlacesAbove p E b 𝔮)) S₀]
    (hfix : ∀ w ∈ S₀, primeAct (New.OddPart.layerTwistAut b 𝔮 1 true)⁻¹ w = w) :
    letI : NeZero (p ^ b) := ⟨pow_ne_zero b (Fact.out : p.Prime).ne_zero⟩
    let cyc := New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (p ^ b)
    let _ : Fintype cyc.range := Fintype.ofFinite cyc.range
    let A := MonoidAlgebra ℤ_[p] cyc.range
    let U := layerPlusSubgroup p E b
    let c := layerPlusConj p E b
    let _ : Finite (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) :=
      U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) := Fintype.ofFinite _
    ∀ {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) A)
      (θ₀ : (ZMod (p ^ b))ˣ × ℤˣ → ℤ),
      let thetaSharp : A := New.OddPart.stickelbergerElemSharpR (R := ℤ_[p]) (G := cyc.range)
        fun a ↦ ((θ₀ (a.1, 1) - θ₀ (-a.1, -1) : ℤ) : ℤ_[p])
      Nonempty ((ℤ_[p] ⊗[ℤ] Sel.Minus (G := primeStab (New.placesDividing (New.OddPart.layerField p E b) p)
          (New.OddPart.layerPlacesAbove p E b 𝔮))
          S₀ (New.OddPart.layerPlacesAbove p E b 𝔮)
          (New.OddPart.layerTwistAut b 𝔮 1 true)) ≃ₗ[ℤ_[p]]
        ((Fin n → A) ⧸ LinearMap.range (Matrix.toLin' A_mat))) →
      (∀ (ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →* Multiplicative New.QZ), ψ c ≠ 1 →
        (∑ g : Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup,
          (New.qzToComplex (ψ g) : ℂ) * (θ₀ (layerPlusEmb p E b g) : ℂ)) =
        (∏ v ∈ B_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
        (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) 𝔮.asIdeal * (𝔮.q : ℂ)) *
        New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0) →
      Module.length ℤ_[p] (A ⧸ Ideal.span {A_mat.det}) =
        ((Nat.card (minusPPart p (New.OddPart.starRayClassAut (ℓ := p) (E := E) b
          (New.OddPart.empty_stable_twist b 1 true)
          (New.OddPart.layerPlacesAbove_stable_twist b 1 true 𝔮)))).factorization p : ℕ∞) ∧
      Module.length ℤ_[p] (A ⧸ Ideal.span {thetaSharp}) =
        ((Nat.card (minusPPart p (New.OddPart.starRayClassAut (ℓ := p) (E := E) b
          (New.OddPart.empty_stable_twist b 1 true)
          (New.OddPart.layerPlacesAbove_stable_twist b 1 true 𝔮)))).factorization p : ℕ∞) := by
  let : NeZero (p ^ b) := ⟨pow_ne_zero b (Fact.out : p.Prime).ne_zero⟩
  intro cyc hFintypeCyc A U c hFinU hFintypeU n A_mat θ₀ thetaSharp ⟨ePres⟩ hθ_eval
  let _ : New.DVR ℤ_[p] := {}
  let _ : Module.Free ℤ_[p] A := Module.Free.of_basis (monoidAlgebraBasis ℤ_[p] cyc.range)
  let _ : Module.Finite ℤ_[p] A := Module.Finite.of_basis (monoidAlgebraBasis ℤ_[p] cyc.range)
  let _ : Fintype (cyc.range →* Multiplicative New.QZ) := Fintype.ofFinite _
  let _ : Fintype ((Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →* Multiplicative New.QZ) :=
    Fintype.ofFinite _
  let xZ : MonoidAlgebra ℤ cyc.range :=
    New.OddPart.stickelbergerElemSharpR (R := ℤ) (G := cyc.range)
      fun a ↦ θ₀ (a.1, 1) - θ₀ (-a.1, -1)
  have hmap_xZ : MonoidAlgebra.mapAlgHom cyc.range (Algebra.ofId ℤ ℤ_[p]) xZ = thetaSharp := by
    unfold xZ thetaSharp New.OddPart.stickelbergerElemSharpR
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [MonoidAlgebra.mapAlgHom_single]
    rfl
  have hnorm_eq :
      ‖∏ ψ ∈ Finset.univ.filter
          (fun ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦
            ψ c ≠ 1),
          ((∏ v ∈ B_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
           (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) 𝔮.asIdeal * (𝔮.q : ℂ)) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ =
      ((Algebra.norm ℤ xZ).natAbs : ℝ) := by
    have h1 : ((Algebra.norm ℤ xZ).natAbs : ℝ) = ‖((Algebra.norm ℤ xZ : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [h1, algebraNorm_monoidAlgebra_int_eq_prod_chars xZ]
    have hcoeff (a : cyc.range) : xZ.coeff a = θ₀ (a.1, 1) - θ₀ (-a.1, -1) :=
      New.OddPart.stickelbergerElemSharpR_coeff (R := ℤ) (fun g : cyc.range ↦ θ₀ (g.1, 1) - θ₀ (-g.1, -1)) a
    simp_rw [hcoeff]
    let eOdd := oddCharEquivCycChar (ℓ := p) (E := E) b
    rw [← Fintype.prod_equiv eOdd _ _ fun _ ↦ rfl]
    congr 1
    refine (Finset.prod_bij (fun ψ _ ↦ ψ.1)
      (fun ψ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, ψ.2⟩)
      (fun ψ₁ _ ψ₂ _ heq ↦ Subtype.ext heq)
      (fun ψ hψ ↦ ⟨⟨ψ, (Finset.mem_filter.1 hψ).2⟩, Finset.mem_univ _, rfl⟩)
      (fun ψ _ ↦ ?_)).symm
    rw [sum_qzToComplex_cyc_signed_eq_layerPlus (ℓ := p) (E := E) b θ₀ ψ.1 ψ.2]
    exact hθ_eval ψ.1 ψ.2
  obtain ⟨habs_ne, hfac_eq⟩ :=
    factorization_smoothed_depleted_odd_L_zero_layerField_eq hp b 𝔮 hη hη𝔮 hq_char B_F hB_F hnorm_eq
  have hnorm_ne : Algebra.norm ℤ xZ ≠ 0 := fun h0 ↦ habs_ne (by rw [h0, Int.natAbs_zero])
  constructor
  · rw [← New.length_quotient_range_toLin'_eq_length_quotient_span_det (O := ℤ_[p]) A_mat,
      ← ePres.length_eq]
    exact length_padicInt_tensor_selMinus_fixed_layerField hp b 𝔮 S₀ hfix
  · have hstep := length_quotient_span_eq_of_algEquiv (AlgEquiv.refl (R := ℤ_[p]) (A₁ := A)) hmap_xZ
    exact hstep.symm.trans <|
      (length_quotient_span_monoidAlgebra_padicInt xZ hnorm_ne).trans
        (congrArg (Nat.cast (R := ℕ∞)) hfac_eq)

/-- **DIRECT ODD-PRIME `ERH.DKRibet.RibetIndexComparison` PRODUCER FOR `ℤ_[p][(cyc).range]`:**
for EVERY odd prime `p ≠ 2`, CM field `E`, layer `b : ℕ`, `IsRelSymbol p E η`, smoothing prime `𝔮`
with `η 𝔮 ≠ 0` and residue characteristic `> [E⁺ : ℚ] + 1`, ANY `B_F` of places with `c ∈ decomp(v)`
(covering `B_F = ∅` AND `B_F = {v ∣ p | c ∈ D_v}`), ANY `G`-stable `S₀` of `c`-fixed places
(covering `S₀ = ∅` AND `S₀ = {w ∣ p | c • w = w}`), ANY square matrix `A_mat` over
`A = MonoidAlgebra ℤ_[p] cyc.range` presenting `ℤ_[p] ⊗[ℤ] Sel.Minus S₀ T c` (as a `ℤ_[p]`-module),
and ANY integral Stickelberger coefficients `θ₀ : (ZMod (p ^ b))ˣ × ℤˣ → ℤ` whose odd-character sums
match the `B_F`-depleted, `𝔮`-smoothed `L(0, ψ)`:
supplies `ERH.DKRibet.RibetIndexComparison A_mat.det thetaSharp` UNCONDITIONALLY! -/
theorem odd_ribetIndexComparison_of_selmer_presentation {p : ℕ} [New.ThePrime p] (hp : p ≠ 2)
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (b : ℕ) (𝔮 : New.FinPlace (maximalRealSubfield E))
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : New.OddPart.IsRelSymbol p E η) (hη𝔮 : η 𝔮.asIdeal ≠ 0)
    (hq_char : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)
    (B_F : Finset (New.FinPlace (maximalRealSubfield E)))
    (hB_F : ∀ v ∈ B_F,
      layerPlusConj p E b ∈
        (New.decompGroup Gal(New.Ω / maximalRealSubfield E) (New.placeOver v)).map
          (QuotientGroup.mk' (layerPlusSubgroup p E b).toSubgroup))
    (S₀ : Set (HeightOneSpectrum (𝓞 (New.OddPart.layerField p E b))))
    [StablePrimes (primeStab (New.placesDividing (New.OddPart.layerField p E b) p)
      (New.OddPart.layerPlacesAbove p E b 𝔮)) S₀]
    (hfix : ∀ w ∈ S₀, primeAct (New.OddPart.layerTwistAut b 𝔮 1 true)⁻¹ w = w) :
    letI : NeZero (p ^ b) := ⟨pow_ne_zero b (Fact.out : p.Prime).ne_zero⟩
    let cyc := New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (p ^ b)
    let _ : Fintype cyc.range := Fintype.ofFinite cyc.range
    let A := MonoidAlgebra ℤ_[p] cyc.range
    let U := layerPlusSubgroup p E b
    let c := layerPlusConj p E b
    let _ : Finite (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) :=
      U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) := Fintype.ofFinite _
    ∀ {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) A)
      (θ₀ : (ZMod (p ^ b))ˣ × ℤˣ → ℤ),
      Nonempty ((ℤ_[p] ⊗[ℤ] Sel.Minus (G := primeStab (New.placesDividing (New.OddPart.layerField p E b) p)
          (New.OddPart.layerPlacesAbove p E b 𝔮))
          S₀ (New.OddPart.layerPlacesAbove p E b 𝔮)
          (New.OddPart.layerTwistAut b 𝔮 1 true)) ≃ₗ[ℤ_[p]]
        ((Fin n → A) ⧸ LinearMap.range (Matrix.toLin' A_mat))) →
      (∀ (ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →* Multiplicative New.QZ), ψ c ≠ 1 →
        (∑ g : Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup,
          (New.qzToComplex (ψ g) : ℂ) * (θ₀ (layerPlusEmb p E b g) : ℂ)) =
        (∏ v ∈ B_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
        (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) 𝔮.asIdeal * (𝔮.q : ℂ)) *
        New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0) →
      ERH.DKRibet.RibetIndexComparison A_mat.det
        (New.OddPart.stickelbergerElemSharpR (R := ℤ_[p]) (G := cyc.range)
          fun a ↦ ((θ₀ (a.1, 1) - θ₀ (-a.1, -1) : ℤ) : ℤ_[p])) := by
  let : NeZero (p ^ b) := ⟨pow_ne_zero b (Fact.out : p.Prime).ne_zero⟩
  intro cyc hFintypeCyc A U c hFinU hFintypeU n A_mat θ₀ hPres hθ_eval
  let _ : New.DVR ℤ_[p] := {}
  let _ : Module.Free ℤ_[p] A := Module.Free.of_basis (monoidAlgebraBasis ℤ_[p] cyc.range)
  let _ : Module.Finite ℤ_[p] A := Module.Finite.of_basis (monoidAlgebraBasis ℤ_[p] cyc.range)
  obtain ⟨hlen_det, hlen_theta⟩ :=
    odd_length_det_and_theta_eq hp b 𝔮 hη hη𝔮 hq_char B_F hB_F S₀ hfix A_mat θ₀ hPres hθ_eval
  exact ERH.DKRibet.RibetIndexComparison.integralLength (O := ℤ_[p])
    (by rw [hlen_theta]; exact WithTop.coe_ne_top)
    (hlen_det.trans hlen_theta.symm)

/-- **Involution (`#`)-variant of `odd_ribetIndexComparison_of_selmer_presentation`:**
directly produces `ERH.DKRibet.RibetIndexComparison A_mat.det (groupRingInvolution ℤ_[p] cyc.range thetaSharp)`
(matching `RibetLayerPresentation.analytic`!). -/
theorem odd_ribetIndexComparison_involution_of_selmer_presentation {p : ℕ} [New.ThePrime p]
    (hp : p ≠ 2) {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (b : ℕ) (𝔮 : New.FinPlace (maximalRealSubfield E))
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : New.OddPart.IsRelSymbol p E η) (hη𝔮 : η 𝔮.asIdeal ≠ 0)
    (hq_char : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)
    (B_F : Finset (New.FinPlace (maximalRealSubfield E)))
    (hB_F : ∀ v ∈ B_F,
      layerPlusConj p E b ∈
        (New.decompGroup Gal(New.Ω / maximalRealSubfield E) (New.placeOver v)).map
          (QuotientGroup.mk' (layerPlusSubgroup p E b).toSubgroup))
    (S₀ : Set (HeightOneSpectrum (𝓞 (New.OddPart.layerField p E b))))
    [StablePrimes (primeStab (New.placesDividing (New.OddPart.layerField p E b) p)
      (New.OddPart.layerPlacesAbove p E b 𝔮)) S₀]
    (hfix : ∀ w ∈ S₀, primeAct (New.OddPart.layerTwistAut b 𝔮 1 true)⁻¹ w = w) :
    letI : NeZero (p ^ b) := ⟨pow_ne_zero b (Fact.out : p.Prime).ne_zero⟩
    let cyc := New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (p ^ b)
    let _ : Fintype cyc.range := Fintype.ofFinite cyc.range
    let A := MonoidAlgebra ℤ_[p] cyc.range
    let U := layerPlusSubgroup p E b
    let c := layerPlusConj p E b
    let _ : Finite (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) :=
      U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) := Fintype.ofFinite _
    ∀ {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) A)
      (θ₀ : (ZMod (p ^ b))ˣ × ℤˣ → ℤ),
      Nonempty ((ℤ_[p] ⊗[ℤ] Sel.Minus (G := primeStab (New.placesDividing (New.OddPart.layerField p E b) p)
          (New.OddPart.layerPlacesAbove p E b 𝔮))
          S₀ (New.OddPart.layerPlacesAbove p E b 𝔮)
          (New.OddPart.layerTwistAut b 𝔮 1 true)) ≃ₗ[ℤ_[p]]
        ((Fin n → A) ⧸ LinearMap.range (Matrix.toLin' A_mat))) →
      (∀ (ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →* Multiplicative New.QZ), ψ c ≠ 1 →
        (∑ g : Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup,
          (New.qzToComplex (ψ g) : ℂ) * (θ₀ (layerPlusEmb p E b g) : ℂ)) =
        (∏ v ∈ B_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
        (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) 𝔮.asIdeal * (𝔮.q : ℂ)) *
        New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0) →
      ERH.DKRibet.RibetIndexComparison A_mat.det
        (New.OddPart.groupRingInvolution ℤ_[p] cyc.range
          (New.OddPart.stickelbergerElemSharpR (R := ℤ_[p]) (G := cyc.range)
            fun a ↦ ((θ₀ (a.1, 1) - θ₀ (-a.1, -1) : ℤ) : ℤ_[p]))) := by
  let : NeZero (p ^ b) := ⟨pow_ne_zero b (Fact.out : p.Prime).ne_zero⟩
  intro cyc hFintypeCyc A U c hFinU hFintypeU n A_mat θ₀ hPres hθ_eval
  let _ : New.DVR ℤ_[p] := {}
  let _ : Module.Free ℤ_[p] A := Module.Free.of_basis (monoidAlgebraBasis ℤ_[p] cyc.range)
  let _ : Module.Finite ℤ_[p] A := Module.Finite.of_basis (monoidAlgebraBasis ℤ_[p] cyc.range)
  obtain ⟨hlen_det, hlen_theta⟩ :=
    odd_length_det_and_theta_eq hp b 𝔮 hη hη𝔮 hq_char B_F hB_F S₀ hfix A_mat θ₀ hPres hθ_eval
  let thetaSharp : A := New.OddPart.stickelbergerElemSharpR (R := ℤ_[p]) (G := cyc.range)
    fun a ↦ ((θ₀ (a.1, 1) - θ₀ (-a.1, -1) : ℤ) : ℤ_[p])
  have hinv_len : Module.length ℤ_[p] (A ⧸ Ideal.span {thetaSharp}) =
      Module.length ℤ_[p] (A ⧸ Ideal.span {New.OddPart.groupRingInvolution ℤ_[p] cyc.range thetaSharp}) :=
    length_quotient_span_eq_of_algEquiv (New.OddPart.groupRingInvolution ℤ_[p] cyc.range) rfl
  exact ERH.DKRibet.RibetIndexComparison.integralLength (O := ℤ_[p])
    (by rw [← hinv_len, hlen_theta]; exact WithTop.coe_ne_top)
    (hlen_det.trans (hlen_theta.symm.trans hinv_len))

/-- **Odd-prime "inclusion implies equality" for `thetaSharp` on `Sel.Minus S₀ T c`:**
if `A_mat.det ∈ Ideal.span {thetaSharp}`, then `Ideal.span {A_mat.det} = Ideal.span {thetaSharp}`! -/
theorem odd_span_det_eq_span_theta_of_mem {p : ℕ} [New.ThePrime p] (hp : p ≠ 2)
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (b : ℕ) (𝔮 : New.FinPlace (maximalRealSubfield E))
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : New.OddPart.IsRelSymbol p E η) (hη𝔮 : η 𝔮.asIdeal ≠ 0)
    (hq_char : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)
    (B_F : Finset (New.FinPlace (maximalRealSubfield E)))
    (hB_F : ∀ v ∈ B_F,
      layerPlusConj p E b ∈
        (New.decompGroup Gal(New.Ω / maximalRealSubfield E) (New.placeOver v)).map
          (QuotientGroup.mk' (layerPlusSubgroup p E b).toSubgroup))
    (S₀ : Set (HeightOneSpectrum (𝓞 (New.OddPart.layerField p E b))))
    [StablePrimes (primeStab (New.placesDividing (New.OddPart.layerField p E b) p)
      (New.OddPart.layerPlacesAbove p E b 𝔮)) S₀]
    (hfix : ∀ w ∈ S₀, primeAct (New.OddPart.layerTwistAut b 𝔮 1 true)⁻¹ w = w) :
    letI : NeZero (p ^ b) := ⟨pow_ne_zero b (Fact.out : p.Prime).ne_zero⟩
    let cyc := New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (p ^ b)
    let _ : Fintype cyc.range := Fintype.ofFinite cyc.range
    let A := MonoidAlgebra ℤ_[p] cyc.range
    let U := layerPlusSubgroup p E b
    let c := layerPlusConj p E b
    let _ : Finite (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) :=
      U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) := Fintype.ofFinite _
    ∀ {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) A)
      (θ₀ : (ZMod (p ^ b))ˣ × ℤˣ → ℤ),
      let thetaSharp : A := New.OddPart.stickelbergerElemSharpR (R := ℤ_[p]) (G := cyc.range)
        fun a ↦ ((θ₀ (a.1, 1) - θ₀ (-a.1, -1) : ℤ) : ℤ_[p])
      Nonempty ((ℤ_[p] ⊗[ℤ] Sel.Minus (G := primeStab (New.placesDividing (New.OddPart.layerField p E b) p)
          (New.OddPart.layerPlacesAbove p E b 𝔮))
          S₀ (New.OddPart.layerPlacesAbove p E b 𝔮)
          (New.OddPart.layerTwistAut b 𝔮 1 true)) ≃ₗ[ℤ_[p]]
        ((Fin n → A) ⧸ LinearMap.range (Matrix.toLin' A_mat))) →
      (∀ (ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →* Multiplicative New.QZ), ψ c ≠ 1 →
        (∑ g : Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup,
          (New.qzToComplex (ψ g) : ℂ) * (θ₀ (layerPlusEmb p E b g) : ℂ)) =
        (∏ v ∈ B_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
        (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) 𝔮.asIdeal * (𝔮.q : ℂ)) *
        New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0) →
      A_mat.det ∈ Ideal.span {thetaSharp} →
      Ideal.span {A_mat.det} = Ideal.span {thetaSharp} := by
  let : NeZero (p ^ b) := ⟨pow_ne_zero b (Fact.out : p.Prime).ne_zero⟩
  intro cyc hFintypeCyc A U c hFinU hFintypeU n A_mat θ₀ thetaSharp hPres hθ_eval hmem
  exact (odd_ribetIndexComparison_of_selmer_presentation hp b 𝔮 hη hη𝔮 hq_char B_F hB_F S₀
    hfix A_mat θ₀ hPres hθ_eval).span_eq hmem

/-- **Odd-prime "inclusion implies equality" for `groupRingInvolution thetaSharp` on `Sel.Minus S₀ T c`.** -/
theorem odd_span_det_eq_span_involution_theta_of_mem {p : ℕ} [New.ThePrime p] (hp : p ≠ 2)
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (b : ℕ) (𝔮 : New.FinPlace (maximalRealSubfield E))
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : New.OddPart.IsRelSymbol p E η) (hη𝔮 : η 𝔮.asIdeal ≠ 0)
    (hq_char : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)
    (B_F : Finset (New.FinPlace (maximalRealSubfield E)))
    (hB_F : ∀ v ∈ B_F,
      layerPlusConj p E b ∈
        (New.decompGroup Gal(New.Ω / maximalRealSubfield E) (New.placeOver v)).map
          (QuotientGroup.mk' (layerPlusSubgroup p E b).toSubgroup))
    (S₀ : Set (HeightOneSpectrum (𝓞 (New.OddPart.layerField p E b))))
    [StablePrimes (primeStab (New.placesDividing (New.OddPart.layerField p E b) p)
      (New.OddPart.layerPlacesAbove p E b 𝔮)) S₀]
    (hfix : ∀ w ∈ S₀, primeAct (New.OddPart.layerTwistAut b 𝔮 1 true)⁻¹ w = w) :
    letI : NeZero (p ^ b) := ⟨pow_ne_zero b (Fact.out : p.Prime).ne_zero⟩
    let cyc := New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (p ^ b)
    let _ : Fintype cyc.range := Fintype.ofFinite cyc.range
    let A := MonoidAlgebra ℤ_[p] cyc.range
    let U := layerPlusSubgroup p E b
    let c := layerPlusConj p E b
    let _ : Finite (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) :=
      U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) := Fintype.ofFinite _
    ∀ {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) A)
      (θ₀ : (ZMod (p ^ b))ˣ × ℤˣ → ℤ),
      let thetaInv : A := New.OddPart.groupRingInvolution ℤ_[p] cyc.range
        (New.OddPart.stickelbergerElemSharpR (R := ℤ_[p]) (G := cyc.range)
          fun a ↦ ((θ₀ (a.1, 1) - θ₀ (-a.1, -1) : ℤ) : ℤ_[p]))
      Nonempty ((ℤ_[p] ⊗[ℤ] Sel.Minus (G := primeStab (New.placesDividing (New.OddPart.layerField p E b) p)
          (New.OddPart.layerPlacesAbove p E b 𝔮))
          S₀ (New.OddPart.layerPlacesAbove p E b 𝔮)
          (New.OddPart.layerTwistAut b 𝔮 1 true)) ≃ₗ[ℤ_[p]]
        ((Fin n → A) ⧸ LinearMap.range (Matrix.toLin' A_mat))) →
      (∀ (ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →* Multiplicative New.QZ), ψ c ≠ 1 →
        (∑ g : Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup,
          (New.qzToComplex (ψ g) : ℂ) * (θ₀ (layerPlusEmb p E b g) : ℂ)) =
        (∏ v ∈ B_F, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
        (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) 𝔮.asIdeal * (𝔮.q : ℂ)) *
        New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0) →
      A_mat.det ∈ Ideal.span {thetaInv} →
      Ideal.span {A_mat.det} = Ideal.span {thetaInv} := by
  let : NeZero (p ^ b) := ⟨pow_ne_zero b (Fact.out : p.Prime).ne_zero⟩
  intro cyc hFintypeCyc A U c hFinU hFintypeU n A_mat θ₀ thetaInv hPres hθ_eval hmem
  exact (odd_ribetIndexComparison_involution_of_selmer_presentation hp b 𝔮 hη hη𝔮 hq_char B_F hB_F
    S₀ hfix A_mat θ₀ hPres hθ_eval).span_eq hmem

end OddSelmerRibetIndex

/-! ### Part 4C: Direct zero-`hθ_eval` `RibetIndexComparison` & Fitting-equality producers for literal `OddClasses.classCoeff` `θ` -/

section LiteralClassCoeffRibetIndex

open NumberField New.Selmer
open scoped MonoidAlgebra TensorProduct New.OddPart.RitterWeiss.Tate.DiscreteCoefficients

/-- **Unconditional odd-character evaluation (`hθ_eval`) for literal `OddClasses.classCoeff` `θ`:**
under `[New.HasUnitSubStar E]`, for ANY prime `ℓ` (odd or `ℓ = 2`), any `IsRelSymbol ℓ E η`, any
smoothing prime `𝔮` with `q₀`, and any literal `OddClasses.lean` partial zeta values `z` and
`𝔮`-smoothed Stickelberger coefficients `θ`, every odd character `ψ` of `Gal(H_b / E⁺)` satisfies
the exact `S_ℓ`-depleted, `𝔮`-smoothed evaluation formula needed by `LayerGroupRingIndex`. -/
theorem sum_qzToComplex_mul_theta_eq_of_hasUnitSubStar {ℓ : ℕ} [New.ThePrime ℓ]
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω] [New.HasUnitSubStar E]
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : New.OddPart.IsRelSymbol ℓ E η) (b : ℕ)
    {𝔮 : New.FinPlace (maximalRealSubfield E)} {q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    {z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ p, New.IsDirichletValue (New.OddPart.classCoeff ℓ η b p) 0 (z p))
    {θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹)) :
    let U := layerPlusSubgroup ℓ E b
    let c := layerPlusConj ℓ E b
    let S_ℓ : Finset (New.FinPlace (maximalRealSubfield E)) :=
      (New.placesDividing (maximalRealSubfield E) ℓ).toFinite.toFinset
    let _ : Finite (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) :=
      U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) := Fintype.ofFinite _
    ∀ (ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →* Multiplicative New.QZ),
      ψ c ≠ 1 →
      (∑ g : Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup,
        (New.qzToComplex (ψ g) : ℂ) * (θ (layerPlusEmb ℓ E b g) : ℂ)) =
      (∏ v ∈ S_ℓ, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
      (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) 𝔮.asIdeal * (𝔮.q : ℂ)) *
      New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0 := by
  intro U c S_ℓ hFinU hFintypeU ψ hψc
  have hψ : ψ ≠ 1 := fun h1 ↦ hψc (by rw [h1]; rfl)
  have hS_ℓ : ∀ v : New.FinPlace (maximalRealSubfield E), v ∈ S_ℓ ↔ η v.asIdeal = 0 := fun v ↦ by
    rw [Set.Finite.mem_toFinset, New.OddPart.isRelSymbol_eq_zero_iff_dvd_prime_of_hasUnitSubStar hη v]
    rfl
  rw [sum_qzToComplex_mul_theta_eq hη b S_ℓ hS_ℓ hq₁ hq₂ hz hθ ψ hψ]
  ring

/-- **Zero-`hθ_eval` odd-prime (`p ≠ 2`) `ERH.DKRibet.RibetIndexComparison` producer for literal
`OddClasses.classCoeff` `θ` on `Sel.Minus S₀ T c`:** under `[New.HasUnitSubStar E]` and
`∀ v ∣ p, c ∈ D_v`, discharges `hθ_eval` automatically via `sum_qzToComplex_mul_theta_eq_of_hasUnitSubStar`. -/
theorem odd_ribetIndexComparison_of_selmer_presentation_of_classCoeff {p : ℕ} [New.ThePrime p]
    (hp : p ≠ 2) {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    [New.HasUnitSubStar E]
    (b : ℕ) (𝔮 : New.FinPlace (maximalRealSubfield E))
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : New.OddPart.IsRelSymbol p E η) {q₀ : (ZMod (p ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (p ^ b))ˣ) : ZMod (p ^ b)) = (𝔮.q : ZMod (p ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    (hq_char : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)
    (hSp : ∀ v ∈ New.placesDividing (maximalRealSubfield E) p,
      layerPlusConj p E b ∈
        (New.decompGroup Gal(New.Ω / maximalRealSubfield E) (New.placeOver v)).map
          (QuotientGroup.mk' (layerPlusSubgroup p E b).toSubgroup))
    {z : (ZMod (p ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ t, New.IsDirichletValue (New.OddPart.classCoeff p η b t) 0 (z t))
    {θ : (ZMod (p ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ t, (θ t : ℂ) = z t - (𝔮.q : ℂ) * z (t * q₀⁻¹))
    (S₀ : Set (HeightOneSpectrum (𝓞 (New.OddPart.layerField p E b))))
    [StablePrimes (primeStab (New.placesDividing (New.OddPart.layerField p E b) p)
      (New.OddPart.layerPlacesAbove p E b 𝔮)) S₀]
    (hfix : ∀ w ∈ S₀, primeAct (New.OddPart.layerTwistAut b 𝔮 1 true)⁻¹ w = w) :
    letI : NeZero (p ^ b) := ⟨pow_ne_zero b (Fact.out : p.Prime).ne_zero⟩
    let cyc := New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (p ^ b)
    let _ : Fintype cyc.range := Fintype.ofFinite cyc.range
    let A := MonoidAlgebra ℤ_[p] cyc.range
    ∀ {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) A),
      Nonempty ((ℤ_[p] ⊗[ℤ] Sel.Minus (G := primeStab (New.placesDividing (New.OddPart.layerField p E b) p)
          (New.OddPart.layerPlacesAbove p E b 𝔮))
          S₀ (New.OddPart.layerPlacesAbove p E b 𝔮)
          (New.OddPart.layerTwistAut b 𝔮 1 true)) ≃ₗ[ℤ_[p]]
        ((Fin n → A) ⧸ LinearMap.range (Matrix.toLin' A_mat))) →
      ERH.DKRibet.RibetIndexComparison A_mat.det
        (New.OddPart.stickelbergerElemSharpR (R := ℤ_[p]) (G := cyc.range)
          fun a ↦ ((θ (a.1, 1) - θ (-a.1, -1) : ℤ) : ℤ_[p])) := by
  let : NeZero (p ^ b) := ⟨pow_ne_zero b (Fact.out : p.Prime).ne_zero⟩
  intro cyc hFintypeCyc A n A_mat hPres
  have hη𝔮 : η 𝔮.asIdeal ≠ 0 := by rw [← hq₂]; exact Units.ne_zero q₀.2
  let S_p : Finset (New.FinPlace (maximalRealSubfield E)) :=
    (New.placesDividing (maximalRealSubfield E) p).toFinite.toFinset
  have hB_F : ∀ v ∈ S_p,
      layerPlusConj p E b ∈
        (New.decompGroup Gal(New.Ω / maximalRealSubfield E) (New.placeOver v)).map
          (QuotientGroup.mk' (layerPlusSubgroup p E b).toSubgroup) :=
    fun v hv ↦ hSp v ((Set.Finite.mem_toFinset _).1 hv)
  exact odd_ribetIndexComparison_of_selmer_presentation hp b 𝔮 hη hη𝔮 hq_char S_p hB_F S₀ hfix
    A_mat θ hPres (sum_qzToComplex_mul_theta_eq_of_hasUnitSubStar hη b hq₁ hq₂ hz hθ)

/-- **Zero-`hθ_eval` involution (`#`)-variant of `odd_ribetIndexComparison_of_selmer_presentation_of_classCoeff`.** -/
theorem odd_ribetIndexComparison_involution_of_selmer_presentation_of_classCoeff {p : ℕ} [New.ThePrime p]
    (hp : p ≠ 2) {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    [New.HasUnitSubStar E]
    (b : ℕ) (𝔮 : New.FinPlace (maximalRealSubfield E))
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : New.OddPart.IsRelSymbol p E η) {q₀ : (ZMod (p ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (p ^ b))ˣ) : ZMod (p ^ b)) = (𝔮.q : ZMod (p ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    (hq_char : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)
    (hSp : ∀ v ∈ New.placesDividing (maximalRealSubfield E) p,
      layerPlusConj p E b ∈
        (New.decompGroup Gal(New.Ω / maximalRealSubfield E) (New.placeOver v)).map
          (QuotientGroup.mk' (layerPlusSubgroup p E b).toSubgroup))
    {z : (ZMod (p ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ t, New.IsDirichletValue (New.OddPart.classCoeff p η b t) 0 (z t))
    {θ : (ZMod (p ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ t, (θ t : ℂ) = z t - (𝔮.q : ℂ) * z (t * q₀⁻¹))
    (S₀ : Set (HeightOneSpectrum (𝓞 (New.OddPart.layerField p E b))))
    [StablePrimes (primeStab (New.placesDividing (New.OddPart.layerField p E b) p)
      (New.OddPart.layerPlacesAbove p E b 𝔮)) S₀]
    (hfix : ∀ w ∈ S₀, primeAct (New.OddPart.layerTwistAut b 𝔮 1 true)⁻¹ w = w) :
    letI : NeZero (p ^ b) := ⟨pow_ne_zero b (Fact.out : p.Prime).ne_zero⟩
    let cyc := New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (p ^ b)
    let _ : Fintype cyc.range := Fintype.ofFinite cyc.range
    let A := MonoidAlgebra ℤ_[p] cyc.range
    ∀ {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) A),
      Nonempty ((ℤ_[p] ⊗[ℤ] Sel.Minus (G := primeStab (New.placesDividing (New.OddPart.layerField p E b) p)
          (New.OddPart.layerPlacesAbove p E b 𝔮))
          S₀ (New.OddPart.layerPlacesAbove p E b 𝔮)
          (New.OddPart.layerTwistAut b 𝔮 1 true)) ≃ₗ[ℤ_[p]]
        ((Fin n → A) ⧸ LinearMap.range (Matrix.toLin' A_mat))) →
      ERH.DKRibet.RibetIndexComparison A_mat.det
        (New.OddPart.groupRingInvolution ℤ_[p] cyc.range
          (New.OddPart.stickelbergerElemSharpR (R := ℤ_[p]) (G := cyc.range)
            fun a ↦ ((θ (a.1, 1) - θ (-a.1, -1) : ℤ) : ℤ_[p]))) := by
  let : NeZero (p ^ b) := ⟨pow_ne_zero b (Fact.out : p.Prime).ne_zero⟩
  intro cyc hFintypeCyc A n A_mat hPres
  have hη𝔮 : η 𝔮.asIdeal ≠ 0 := by rw [← hq₂]; exact Units.ne_zero q₀.2
  let S_p : Finset (New.FinPlace (maximalRealSubfield E)) :=
    (New.placesDividing (maximalRealSubfield E) p).toFinite.toFinset
  have hB_F : ∀ v ∈ S_p,
      layerPlusConj p E b ∈
        (New.decompGroup Gal(New.Ω / maximalRealSubfield E) (New.placeOver v)).map
          (QuotientGroup.mk' (layerPlusSubgroup p E b).toSubgroup) :=
    fun v hv ↦ hSp v ((Set.Finite.mem_toFinset _).1 hv)
  exact odd_ribetIndexComparison_involution_of_selmer_presentation hp b 𝔮 hη hη𝔮 hq_char S_p hB_F
    S₀ hfix A_mat θ hPres (sum_qzToComplex_mul_theta_eq_of_hasUnitSubStar hη b hq₁ hq₂ hz hθ)

/-- **Zero-`hθ_eval` odd-prime "inclusion implies equality" for literal `OddClasses.classCoeff` `θ`.** -/
theorem odd_span_det_eq_span_theta_of_mem_of_classCoeff {p : ℕ} [New.ThePrime p]
    (hp : p ≠ 2) {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    [New.HasUnitSubStar E]
    (b : ℕ) (𝔮 : New.FinPlace (maximalRealSubfield E))
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : New.OddPart.IsRelSymbol p E η) {q₀ : (ZMod (p ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (p ^ b))ˣ) : ZMod (p ^ b)) = (𝔮.q : ZMod (p ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    (hq_char : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)
    (hSp : ∀ v ∈ New.placesDividing (maximalRealSubfield E) p,
      layerPlusConj p E b ∈
        (New.decompGroup Gal(New.Ω / maximalRealSubfield E) (New.placeOver v)).map
          (QuotientGroup.mk' (layerPlusSubgroup p E b).toSubgroup))
    {z : (ZMod (p ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ t, New.IsDirichletValue (New.OddPart.classCoeff p η b t) 0 (z t))
    {θ : (ZMod (p ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ t, (θ t : ℂ) = z t - (𝔮.q : ℂ) * z (t * q₀⁻¹))
    (S₀ : Set (HeightOneSpectrum (𝓞 (New.OddPart.layerField p E b))))
    [StablePrimes (primeStab (New.placesDividing (New.OddPart.layerField p E b) p)
      (New.OddPart.layerPlacesAbove p E b 𝔮)) S₀]
    (hfix : ∀ w ∈ S₀, primeAct (New.OddPart.layerTwistAut b 𝔮 1 true)⁻¹ w = w) :
    letI : NeZero (p ^ b) := ⟨pow_ne_zero b (Fact.out : p.Prime).ne_zero⟩
    let cyc := New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (p ^ b)
    let _ : Fintype cyc.range := Fintype.ofFinite cyc.range
    let A := MonoidAlgebra ℤ_[p] cyc.range
    ∀ {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) A),
      let thetaSharp : A := New.OddPart.stickelbergerElemSharpR (R := ℤ_[p]) (G := cyc.range)
        fun a ↦ ((θ (a.1, 1) - θ (-a.1, -1) : ℤ) : ℤ_[p])
      Nonempty ((ℤ_[p] ⊗[ℤ] Sel.Minus (G := primeStab (New.placesDividing (New.OddPart.layerField p E b) p)
          (New.OddPart.layerPlacesAbove p E b 𝔮))
          S₀ (New.OddPart.layerPlacesAbove p E b 𝔮)
          (New.OddPart.layerTwistAut b 𝔮 1 true)) ≃ₗ[ℤ_[p]]
        ((Fin n → A) ⧸ LinearMap.range (Matrix.toLin' A_mat))) →
      A_mat.det ∈ Ideal.span {thetaSharp} →
      Ideal.span {A_mat.det} = Ideal.span {thetaSharp} := by
  let : NeZero (p ^ b) := ⟨pow_ne_zero b (Fact.out : p.Prime).ne_zero⟩
  intro cyc hFintypeCyc A n A_mat thetaSharp hPres hmem
  exact (odd_ribetIndexComparison_of_selmer_presentation_of_classCoeff hp b 𝔮 hη hq₁ hq₂ hq_char
    hSp hz hθ S₀ hfix A_mat hPres).span_eq hmem

/-- **Zero-`hθ_eval` odd-prime involution "inclusion implies equality" for literal `OddClasses.classCoeff` `θ`.** -/
theorem odd_span_det_eq_span_involution_theta_of_mem_of_classCoeff {p : ℕ} [New.ThePrime p]
    (hp : p ≠ 2) {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    [New.HasUnitSubStar E]
    (b : ℕ) (𝔮 : New.FinPlace (maximalRealSubfield E))
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : New.OddPart.IsRelSymbol p E η) {q₀ : (ZMod (p ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (p ^ b))ˣ) : ZMod (p ^ b)) = (𝔮.q : ZMod (p ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    (hq_char : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)
    (hSp : ∀ v ∈ New.placesDividing (maximalRealSubfield E) p,
      layerPlusConj p E b ∈
        (New.decompGroup Gal(New.Ω / maximalRealSubfield E) (New.placeOver v)).map
          (QuotientGroup.mk' (layerPlusSubgroup p E b).toSubgroup))
    {z : (ZMod (p ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ t, New.IsDirichletValue (New.OddPart.classCoeff p η b t) 0 (z t))
    {θ : (ZMod (p ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ t, (θ t : ℂ) = z t - (𝔮.q : ℂ) * z (t * q₀⁻¹))
    (S₀ : Set (HeightOneSpectrum (𝓞 (New.OddPart.layerField p E b))))
    [StablePrimes (primeStab (New.placesDividing (New.OddPart.layerField p E b) p)
      (New.OddPart.layerPlacesAbove p E b 𝔮)) S₀]
    (hfix : ∀ w ∈ S₀, primeAct (New.OddPart.layerTwistAut b 𝔮 1 true)⁻¹ w = w) :
    letI : NeZero (p ^ b) := ⟨pow_ne_zero b (Fact.out : p.Prime).ne_zero⟩
    let cyc := New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (p ^ b)
    let _ : Fintype cyc.range := Fintype.ofFinite cyc.range
    let A := MonoidAlgebra ℤ_[p] cyc.range
    ∀ {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) A),
      let thetaInv : A := New.OddPart.groupRingInvolution ℤ_[p] cyc.range
        (New.OddPart.stickelbergerElemSharpR (R := ℤ_[p]) (G := cyc.range)
          fun a ↦ ((θ (a.1, 1) - θ (-a.1, -1) : ℤ) : ℤ_[p]))
      Nonempty ((ℤ_[p] ⊗[ℤ] Sel.Minus (G := primeStab (New.placesDividing (New.OddPart.layerField p E b) p)
          (New.OddPart.layerPlacesAbove p E b 𝔮))
          S₀ (New.OddPart.layerPlacesAbove p E b 𝔮)
          (New.OddPart.layerTwistAut b 𝔮 1 true)) ≃ₗ[ℤ_[p]]
        ((Fin n → A) ⧸ LinearMap.range (Matrix.toLin' A_mat))) →
      A_mat.det ∈ Ideal.span {thetaInv} →
      Ideal.span {A_mat.det} = Ideal.span {thetaInv} := by
  let : NeZero (p ^ b) := ⟨pow_ne_zero b (Fact.out : p.Prime).ne_zero⟩
  intro cyc hFintypeCyc A n A_mat thetaInv hPres hmem
  exact (odd_ribetIndexComparison_involution_of_selmer_presentation_of_classCoeff hp b 𝔮 hη hq₁ hq₂
    hq_char hSp hz hθ S₀ hfix A_mat hPres).span_eq hmem

section DyadicClassCoeffRibetIndex

local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
local instance (b : ℕ) {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω] :
    Algebra (maximalRealSubfield E) (New.OddPart.layerField 2 E b) :=
  New.OddPart.RitterWeiss.Tate.layerBaseAlgebra b
local instance (b : ℕ) {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω] :
    CommGroup (New.OddPart.layerField 2 E b ≃ₐ[maximalRealSubfield E] New.OddPart.layerField 2 E b) :=
  layerAutCommGroup 2 E b
local instance (b : ℕ) {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω] :
    Algebra (MonoidAlgebra ℤ (New.OddPart.layerField 2 E b ≃ₐ[maximalRealSubfield E] New.OddPart.layerField 2 E b))
      (minusGroupRing ℤ_[2] (New.OddPart.layerField 2 E b ≃ₐ[maximalRealSubfield E] New.OddPart.layerField 2 E b)
        (New.OddPart.RitterWeiss.Tate.layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true)) :=
  New.OddPart.RitterWeiss.Tate.minusScalarAlgebra ℤ_[2]
    (New.OddPart.RitterWeiss.Tate.layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true)

/-- **Zero-`hθ_eval` dyadic (`ℓ = 2`) `ERH.DKRibet.RibetIndexComparison` producer on `DyadicLayerIndex`'s
actual cone `M` for literal `OddClasses.classCoeff` `θ`:**
under `[New.HasUnitSubStar E]` and `∀ v ∣ 2, c ∈ D_v`, discharges `hθ_eval` automatically via
`sum_qzToComplex_mul_theta_eq_of_hasUnitSubStar`. -/
theorem dyadic_ribetIndexComparison_of_layer_cone_of_classCoeff
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω] [New.HasUnitSubStar E]
    (b : ℕ) (prime : New.FinPlace (maximalRealSubfield E))
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : New.OddPart.IsRelSymbol 2 E η) {q₀ : (ZMod (2 ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (2 ^ b))ˣ) : ZMod (2 ^ b)) = (prime.q : ZMod (2 ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η prime.asIdeal)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ prime.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)
    (hS2 : ∀ v ∈ New.placesDividing (maximalRealSubfield E) 2,
      layerPlusConj 2 E b ∈
        (New.decompGroup Gal(New.Ω / maximalRealSubfield E) (New.placeOver v)).map
          (QuotientGroup.mk' (layerPlusSubgroup 2 E b).toSubgroup))
    {z_val : (ZMod (2 ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ t, New.IsDirichletValue (New.OddPart.classCoeff 2 η b t) 0 (z_val t))
    {θ : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ t, (θ t : ℂ) = z_val t - (prime.q : ℂ) * z_val (t * q₀⁻¹)) :
    let base := maximalRealSubfield E
    let H := New.OddPart.layerField 2 E b
    let G := H ≃ₐ[base] H
    let cAut : G := New.OddPart.RitterWeiss.Tate.layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
    let A := minusGroupRing ℤ_[2] G cAut
    let fixed := New.OddPart.RitterWeiss.Tate.cmFixedPlaces base (New.OddPart.RitterWeiss.Tate.dyadicPlaces (E := E) b)
    let arch : Finset (InfinitePlace H) := Finset.univ
    let smoothAt := New.OddPart.layerPlacesAbove 2 E b prime
    let w₀ := New.OddPart.RitterWeiss.Tate.layerRealPlace (ℓ := 2) (E := E) b
    let i₀ : fixed ⊕ arch := Sum.inr ⟨w₀, Finset.mem_univ w₀⟩
    let D := New.OddPart.RitterWeiss.Tate.orbitDecomposition (F := base) fixed arch i₀
    let emb := New.OddPart.RitterWeiss.Tate.orbitEmbedding (F := base) fixed arch i₀
    ∀ (z : New.Z2 (New.OddPart.RitterWeiss.Tate.galoisClassRep base H))
      (p : ∀ j, New.Z2 (New.OddPart.RitterWeiss.Tate.orbitLocalRep (F := base) fixed arch i₀ j))
      (h : ∀ j, New.OddPart.RitterWeiss.Tate.CompatibleClasses (p j) z
        (New.OddPart.RitterWeiss.Tate.subgroupIncl (D j)) (emb j))
      {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) A),
      let u := New.OddPart.RitterWeiss.Tate.cmFixedResidualCoefficient
        (New.OddPart.RitterWeiss.Tate.dyadicPlaces (E := E) b)
        (New.OddPart.RitterWeiss.Tate.dyadicPlaces_stable (E := E) b)
        smoothAt (New.OddPart.RitterWeiss.Tate.layerSmoothing_stable (E := E) b prime)
      let M := New.OddPart.RitterWeiss.Tate.AssembledModule z D p emb h u
      Nonempty ((A ⊗[ℤ[G]] M) ≃ₗ[A] ((Fin n → A) ⧸ LinearMap.range (Matrix.toLin' A_mat))) →
      ERH.DKRibet.RibetIndexComparison A_mat.det
        (algebraMap ℤ[G] A (New.OddPart.RitterWeiss.Tate.inverseClassTheta (E := E) b θ)) := by
  intro base H G cAut A fixed arch smoothAt w₀ i₀ D emb z p h n A_mat u M hPres
  have hηq : η prime.asIdeal ≠ 0 := by rw [← hq₂]; exact Units.ne_zero q₀.2
  have hBF_eq : ((New.placesDividing base 2).toFinite.toFinset).filter
      (fun v ↦ layerPlusConj 2 E b ∈
        (New.decompGroup Gal(New.Ω / base) (New.placeOver v)).map
          (QuotientGroup.mk' (layerPlusSubgroup 2 E b).toSubgroup)) =
      (New.placesDividing base 2).toFinite.toFinset :=
    Finset.filter_true_of_mem fun v hv ↦ hS2 v ((Set.Finite.mem_toFinset _).1 hv)
  refine dyadic_ribetIndexComparison_of_layer_cone b prime hη hηq hchar z p h A_mat θ hPres ?_
  intro ψ hψc
  rw [hBF_eq]
  exact sum_qzToComplex_mul_theta_eq_of_hasUnitSubStar hη b hq₁ hq₂ hz hθ ψ hψc

/-- **Zero-`hθ_eval` dyadic (`ℓ = 2`) "inclusion implies equality" on `DyadicLayerIndex`'s actual
cone `M` for literal `OddClasses.classCoeff` `θ`.** -/
theorem dyadic_span_det_eq_span_theta_of_mem_of_classCoeff
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω] [New.HasUnitSubStar E]
    (b : ℕ) (prime : New.FinPlace (maximalRealSubfield E))
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : New.OddPart.IsRelSymbol 2 E η) {q₀ : (ZMod (2 ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (2 ^ b))ˣ) : ZMod (2 ^ b)) = (prime.q : ZMod (2 ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η prime.asIdeal)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ prime.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)
    (hS2 : ∀ v ∈ New.placesDividing (maximalRealSubfield E) 2,
      layerPlusConj 2 E b ∈
        (New.decompGroup Gal(New.Ω / maximalRealSubfield E) (New.placeOver v)).map
          (QuotientGroup.mk' (layerPlusSubgroup 2 E b).toSubgroup))
    {z_val : (ZMod (2 ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ t, New.IsDirichletValue (New.OddPart.classCoeff 2 η b t) 0 (z_val t))
    {θ : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ t, (θ t : ℂ) = z_val t - (prime.q : ℂ) * z_val (t * q₀⁻¹)) :
    let base := maximalRealSubfield E
    let H := New.OddPart.layerField 2 E b
    let G := H ≃ₐ[base] H
    let cAut : G := New.OddPart.RitterWeiss.Tate.layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
    let A := minusGroupRing ℤ_[2] G cAut
    let fixed := New.OddPart.RitterWeiss.Tate.cmFixedPlaces base (New.OddPart.RitterWeiss.Tate.dyadicPlaces (E := E) b)
    let arch : Finset (InfinitePlace H) := Finset.univ
    let smoothAt := New.OddPart.layerPlacesAbove 2 E b prime
    let w₀ := New.OddPart.RitterWeiss.Tate.layerRealPlace (ℓ := 2) (E := E) b
    let i₀ : fixed ⊕ arch := Sum.inr ⟨w₀, Finset.mem_univ w₀⟩
    let D := New.OddPart.RitterWeiss.Tate.orbitDecomposition (F := base) fixed arch i₀
    let emb := New.OddPart.RitterWeiss.Tate.orbitEmbedding (F := base) fixed arch i₀
    ∀ (z : New.Z2 (New.OddPart.RitterWeiss.Tate.galoisClassRep base H))
      (p : ∀ j, New.Z2 (New.OddPart.RitterWeiss.Tate.orbitLocalRep (F := base) fixed arch i₀ j))
      (h : ∀ j, New.OddPart.RitterWeiss.Tate.CompatibleClasses (p j) z
        (New.OddPart.RitterWeiss.Tate.subgroupIncl (D j)) (emb j))
      {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) A),
      let u := New.OddPart.RitterWeiss.Tate.cmFixedResidualCoefficient
        (New.OddPart.RitterWeiss.Tate.dyadicPlaces (E := E) b)
        (New.OddPart.RitterWeiss.Tate.dyadicPlaces_stable (E := E) b)
        smoothAt (New.OddPart.RitterWeiss.Tate.layerSmoothing_stable (E := E) b prime)
      let M := New.OddPart.RitterWeiss.Tate.AssembledModule z D p emb h u
      let θA : A := algebraMap ℤ[G] A (New.OddPart.RitterWeiss.Tate.inverseClassTheta (E := E) b θ)
      Nonempty ((A ⊗[ℤ[G]] M) ≃ₗ[A] ((Fin n → A) ⧸ LinearMap.range (Matrix.toLin' A_mat))) →
      A_mat.det ∈ Ideal.span {θA} →
      Ideal.span {A_mat.det} = Ideal.span {θA} := by
  intro base H G cAut A fixed arch smoothAt w₀ i₀ D emb z p h n A_mat u M θA hPres hmem
  exact (dyadic_ribetIndexComparison_of_layer_cone_of_classCoeff b prime hη hq₁ hq₂ hchar hS2 hz hθ
    z p h A_mat hPres).span_eq hmem

end DyadicClassCoeffRibetIndex

end LiteralClassCoeffRibetIndex

/-! ## Part 5A: `E-RW` `markedFiniteSquare` Dyadic `B = ∅` Fitting Equality & Iterated Finite-Place Join -/

section MarkedEmptyDyadicFitting

open NumberField New.Selmer New.OddPart.RitterWeiss New.OddPart.RitterWeiss.Tate
open scoped MonoidAlgebra TensorProduct DiscreteCoefficients

private abbrev lgrUpper {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :=
  let w := markedFinitePlace (F := F) A base h j
  (Rep.ind (MulAction.stabilizer (K ≃ₐ[F] K) w).subtype
    (Rep.of (action (localFundamentalCocycle F w)))).ρ.asModule

private abbrev lgrLower {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :=
  let w := markedFinitePlace (F := F) A base h j
  (Rep.ind (MulAction.stabilizer (K ≃ₐ[F] K) w).subtype
    (Rep.of (Representation.leftRegular ℤ (MulAction.stabilizer (K ≃ₐ[F] K) w)))).ρ.asModule

private local instance instLGRUpperAdd {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :
    AddCommGroup (lgrUpper (F := F) A base h j) := inferInstance

private local instance instLGRUpperModule {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :
    Module ℤ[K ≃ₐ[F] K] (lgrUpper (F := F) A base h j) := inferInstance

private local instance instLGRLowerAdd {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :
    AddCommGroup (lgrLower (F := F) A base h j) := inferInstance

private local instance instLGRLowerModule {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :
    Module ℤ[K ≃ₐ[F] K] (lgrLower (F := F) A base h j) := inferInstance

private abbrev lgrArchUpper {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] (B : Finset (New.FinPlace K))
    (base : B ⊕ (Finset.univ : Finset (InfinitePlace K))) (A : Finset (InfinitePlace K))
    (j : exceptionalOrbits (F := F) B A) :=
  let w := markedArchPlace (F := F) B base A j
  (Rep.ind (MulAction.stabilizer (K ≃ₐ[F] K) w).subtype
    (Rep.of (action (localFundamentalCocycle F w)))).ρ.asModule

private abbrev lgrArchLower {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] (B : Finset (New.FinPlace K))
    (base : B ⊕ (Finset.univ : Finset (InfinitePlace K))) (A : Finset (InfinitePlace K))
    (j : exceptionalOrbits (F := F) B A) :=
  let w := markedArchPlace (F := F) B base A j
  (Rep.ind (MulAction.stabilizer (K ≃ₐ[F] K) w).subtype
    (Rep.of (Representation.leftRegular ℤ (MulAction.stabilizer (K ≃ₐ[F] K) w)))).ρ.asModule

private local instance instLGRArchUpperAdd {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] (B : Finset (New.FinPlace K))
    (base : B ⊕ (Finset.univ : Finset (InfinitePlace K))) (A : Finset (InfinitePlace K))
    (j : exceptionalOrbits (F := F) B A) :
    AddCommGroup (lgrArchUpper (F := F) B base A j) := inferInstance

private local instance instLGRArchUpperModule {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] (B : Finset (New.FinPlace K))
    (base : B ⊕ (Finset.univ : Finset (InfinitePlace K))) (A : Finset (InfinitePlace K))
    (j : exceptionalOrbits (F := F) B A) :
    Module ℤ[K ≃ₐ[F] K] (lgrArchUpper (F := F) B base A j) := inferInstance

private local instance instLGRArchLowerAdd {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] (B : Finset (New.FinPlace K))
    (base : B ⊕ (Finset.univ : Finset (InfinitePlace K))) (A : Finset (InfinitePlace K))
    (j : exceptionalOrbits (F := F) B A) :
    AddCommGroup (lgrArchLower (F := F) B base A j) := inferInstance

private local instance instLGRArchLowerModule {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] (B : Finset (New.FinPlace K))
    (base : B ⊕ (Finset.univ : Finset (InfinitePlace K))) (A : Finset (InfinitePlace K))
    (j : exceptionalOrbits (F := F) B A) :
    Module ℤ[K ≃ₐ[F] K] (lgrArchLower (F := F) B base A j) := inferInstance

section FinitePlaceJoinBaseChange

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K] [IsTotallyComplex K]

private theorem kills_of_square_eq {G : Type} [Group G] (c : G)
    {L₀ L₁ G₀ G₁ : Type} [AddCommGroup L₀] [Module ℤ[G] L₀] [AddCommGroup L₁] [Module ℤ[G] L₁]
    [AddCommGroup G₀] [Module ℤ[G] G₀] [AddCommGroup G₁] [Module ℤ[G] G₁]
    {P₁ P₂ : TateSquare ℤ[G] L₀ L₁ G₀ G₁} (h : P₁ = P₂) (r : ℤ[G])
    (hk : ∀ t : Nabla P₁, (1 : ℤ_[2]) ⊗ₜ[ℤ] (Submodule.Quotient.mk (r • t) :
      Nabla P₁ ⧸ normImage c (Nabla P₁)) = 0) :
    ∀ t : Nabla P₂, (1 : ℤ_[2]) ⊗ₜ[ℤ] (Submodule.Quotient.mk (r • t) :
      Nabla P₂ ⧸ normImage c (Nabla P₂)) = 0 := by
  subst h
  exact hk

private theorem kills_localGlobal_of_kills_markedFull
    {D : Finset (New.FinPlace K)}
    (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (T : Set (New.FinPlace K))
    (hD : ∀ (g : K ≃ₐ[F] K) w, w ∈ D → g • w ∈ D)
    (hT : ∀ (g : K ≃ₐ[F] K) w, w ∈ T → g • w ∈ T)
    (c : K ≃ₐ[F] K) (r : ℤ[K ≃ₐ[F] K]) :
    let allArch : Finset (InfinitePlace K) := Finset.univ
    let hA : ∀ (g : K ≃ₐ[F] K) w, w ∈ allArch → g • w ∈ allArch := fun _ _ _ ↦ Finset.mem_univ _
    let M_D := Nabla (markedFiniteSquare (F := F) allArch base T hD hA hT (Finset.Subset.refl D))
    let M_loc := AssembledModule (globalFundamentalCocycle F K)
      (orbitDecomposition (F := F) D allArch base)
      (fun j ↦ localFundamentalCocycle F (orbitPlace (F := F) D allArch base j))
      (orbitEmbedding (F := F) D allArch base)
      (fun j ↦ compatible_localFundamentalCocycle_globalFundamentalCocycle F
        (orbitPlace (F := F) D allArch base j))
      (localizedResidualCoefficient D allArch T hD hA hT (fun v _ ↦ IsTotallyComplex.isComplex v))
    (∀ t : M_D, (1 : ℤ_[2]) ⊗ₜ[ℤ] (Submodule.Quotient.mk (r • t) : M_D ⧸ normImage c M_D) = 0) →
    ∀ t : M_loc, (1 : ℤ_[2]) ⊗ₜ[ℤ] (Submodule.Quotient.mk (r • t) : M_loc ⧸ normImage c M_loc) = 0 := by
  intro allArch hA M_D M_loc hk
  have hsq : markedFiniteSquare (F := F) allArch base T hD hA hT (Finset.Subset.refl D) =
      localGlobalSquare (globalFundamentalCocycle F K)
        (orbitDecomposition (F := F) D allArch base)
        (fun j ↦ localFundamentalCocycle F (orbitPlace (F := F) D allArch base j))
        (orbitEmbedding (F := F) D allArch base)
        (fun j ↦ compatible_localFundamentalCocycle_globalFundamentalCocycle F
          (orbitPlace (F := F) D allArch base j))
        (localizedResidualCoefficient D allArch T hD hA hT (fun v _ ↦ IsTotallyComplex.isComplex v)) :=
    rfl
  exact kills_of_square_eq c hsq r hk

private theorem mem_fitt_markedFiniteSquare_of_eq
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    [IsGalois F K] [IsTotallyComplex K]
    {B₁ B₂ D : Finset (New.FinPlace K)} (hEq : B₁ = B₂)
    (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (T : Set (New.FinPlace K))
    (hB₁ : ∀ (g : K ≃ₐ[F] K) w, w ∈ B₁ → g • w ∈ B₁)
    (hB₂ : ∀ (g : K ≃ₐ[F] K) w, w ∈ B₂ → g • w ∈ B₂)
    (hT : ∀ (g : K ≃ₐ[F] K) w, w ∈ T → g • w ∈ T)
    (h₁ : B₁ ⊆ D) (h₂ : B₂ ⊆ D)
    (hcomm : ∀ x y : K ≃ₐ[F] K, x * y = y * x) :
    letI : CommGroup (K ≃ₐ[F] K) :=
      { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
    let allArch : Finset (InfinitePlace K) := Finset.univ
    let hA : ∀ (g : K ≃ₐ[F] K) w, w ∈ allArch → g • w ∈ allArch := fun _ _ _ ↦ Finset.mem_univ _
    ∀ {R : Type} [CommRing R] [Algebra ℤ[K ≃ₐ[F] K] R]
      [Module.Finite R (R ⊗[ℤ[K ≃ₐ[F] K]] Nabla (markedFiniteSquare (F := F) allArch base T hB₁ hA hT h₁))]
      [Module.Finite R (R ⊗[ℤ[K ≃ₐ[F] K]] Nabla (markedFiniteSquare (F := F) allArch base T hB₂ hA hT h₂))]
      {x : R},
      x ∈ New.Selmer.fitt R (R ⊗[ℤ[K ≃ₐ[F] K]] Nabla (markedFiniteSquare (F := F) allArch base T hB₁ hA hT h₁)) →
      x ∈ New.Selmer.fitt R (R ⊗[ℤ[K ≃ₐ[F] K]] Nabla (markedFiniteSquare (F := F) allArch base T hB₂ hA hT h₂)) := by
  subst hEq
  intro allArch hA R _ _ _ _ x hx
  exact hx

/-- **Base-changed `E-RW` finite-place join:** for ANY commutative Galois group `G = K ≃ₐ[F] K`,
ANY `G`-stable `B ⊆ D`, ANY finite orbit `M = finitePlaceOrbit v` disjoint from `B` and `T` with
`B ∪ M ⊆ D`, ANY `s` in the stabilizer of the moved orbit representative, and ANY `ℤ[G]`-algebra
`R` (in particular `A = minusGroupRing ℤ_[2] G c`), multiplying by `[s] - 1` maps
`fitt R (R ⊗[ℤ[G]] Nabla (markedFiniteSquare ... B))` into
`fitt R (R ⊗[ℤ[G]] Nabla (markedFiniteSquare ... (B ∪ M)))`. -/
theorem sub_one_mul_mem_fitt_markedFiniteSquare_union_baseChange
    {B D : Finset (New.FinPlace K)}
    (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (T : Set (New.FinPlace K)) (hT_fin : T.Finite)
    (hB : ∀ (g : K ≃ₐ[F] K) w, w ∈ B → g • w ∈ B)
    (hT : ∀ (g : K ≃ₐ[F] K) w, w ∈ T → g • w ∈ T)
    (v : New.FinPlace K)
    (hd : Disjoint B (finitePlaceOrbit (F := F) v))
    (hBT : Disjoint (B : Set (New.FinPlace K)) T)
    (hMT : ∀ w ∈ finitePlaceOrbit (F := F) v, w ∉ T)
    (h : B ∪ finitePlaceOrbit (F := F) v ⊆ D)
    (hcomm : ∀ x y : K ≃ₐ[F] K, x * y = y * x)
    (s : K ≃ₐ[F] K)
    (hs : s ∈ MulAction.stabilizer (K ≃ₐ[F] K)
      (markedFinitePlace (F := F) (Finset.univ : Finset (InfinitePlace K)) base h
        (movedFiniteOrbit (F := F) (Finset.univ : Finset (InfinitePlace K)) v B))) :
    letI : CommGroup (K ≃ₐ[F] K) :=
      { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
    let allArch : Finset (InfinitePlace K) := Finset.univ
    let hA : ∀ (g : K ≃ₐ[F] K) w, w ∈ allArch → g • w ∈ allArch := fun _ _ _ ↦ Finset.mem_univ _
    let M₁ := Nabla (markedFiniteSquare (F := F) allArch base T hB hA hT
      (Finset.subset_union_left.trans h))
    let M₂ := Nabla (markedFiniteSquare (F := F) allArch base T
      (finitePlaceOrbit_union_stable B v hB) hA hT h)
    ∀ {R : Type} [CommRing R] [Algebra ℤ[K ≃ₐ[F] K] R]
      [Module.Finite R (R ⊗[ℤ[K ≃ₐ[F] K]] M₁)]
      [Module.Finite R (R ⊗[ℤ[K ≃ₐ[F] K]] M₂)] {x : R},
      x ∈ New.Selmer.fitt R (R ⊗[ℤ[K ≃ₐ[F] K]] M₁) →
      algebraMap ℤ[K ≃ₐ[F] K] R (MonoidAlgebra.of ℤ (K ≃ₐ[F] K) s - 1) * x ∈
        New.Selmer.fitt R (R ⊗[ℤ[K ≃ₐ[F] K]] M₂) := by
  let : CommGroup (K ≃ₐ[F] K) :=
    { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
  intro allArch hA M₁ M₂ R _ _ _ _ x hx
  let w₀ : InfinitePlace K := Classical.choice inferInstance
  let i₀₁ : B ⊕ allArch := Sum.inr ⟨w₀, Finset.mem_univ w₀⟩
  let i₀₂ : (B ∪ finitePlaceOrbit (F := F) v : Finset (New.FinPlace K)) ⊕ allArch :=
    Sum.inr ⟨w₀, Finset.mem_univ w₀⟩
  have hBM_T : Disjoint ((B ∪ finitePlaceOrbit (F := F) v : Finset (New.FinPlace K)) : Set (New.FinPlace K)) T := by
    rw [Finset.coe_union, Set.disjoint_union_left]
    exact ⟨hBT, Set.disjoint_left.2 fun w hw hT' ↦ hMT w hw hT'⟩
  have hfin1Z : Module.Finite ℤ M₁ :=
    finite_nabla_markedFiniteSquare (F := F) allArch base T hB hA hT
      (Finset.subset_union_left.trans h) hBT hT_fin i₀₁
  have hfin2Z : Module.Finite ℤ M₂ :=
    finite_nabla_markedFiniteSquare (F := F) allArch base T
      (finitePlaceOrbit_union_stable B v hB) hA hT h hBM_T hT_fin i₀₂
  let _ : Module.Finite ℤ[K ≃ₐ[F] K] M₁ := Module.Finite.of_restrictScalars_finite ℤ _ _
  let _ : Module.Finite ℤ[K ≃ₐ[F] K] M₂ := Module.Finite.of_restrictScalars_finite ℤ _ _
  have hle_int :
      Ideal.span {MonoidAlgebra.of ℤ (K ≃ₐ[F] K) s - 1} * New.Selmer.fitt ℤ[K ≃ₐ[F] K] M₁ ≤
        New.Selmer.fitt ℤ[K ≃ₐ[F] K] M₂ := by
    rw [Ideal.mul_le]
    intro r hr y hy
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hr
    rw [mul_comm _ q, mul_assoc]
    exact Ideal.mul_mem_left _ q
      (@sub_one_mul_mem_fitt_markedFiniteSquare_union F K _ _ _ _ _ _ _ B D allArch base T hB hA hT
        v hd hMT h hcomm s hs (orbitOf B allArch i₀₁) _ _ y hy)
  have hmap := Ideal.map_mono (f := algebraMap ℤ[K ≃ₐ[F] K] R) hle_int
  rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton,
    ← New.Selmer.fitt_baseChange (R := ℤ[K ≃ₐ[F] K]) (R' := R) (M := M₁),
    ← New.Selmer.fitt_baseChange (R := ℤ[K ≃ₐ[F] K]) (R' := R) (M := M₂)] at hmap
  exact hmap (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) hx)

/-- Pairwise disjointness of a list of finite orbits added successively to `B`. -/
def FinOrbitsDisjoint (B : Finset (New.FinPlace K)) : List (New.FinPlace K) → Prop
  | [] => True
  | v :: vs => Disjoint B (finitePlaceOrbit (F := F) v) ∧
      FinOrbitsDisjoint (B ∪ finitePlaceOrbit (F := F) v) vs

/-- Cumulative union of `B` with the Galois orbits of a list of finite places. -/
def finiteOrbitUnion (B : Finset (New.FinPlace K)) : List (New.FinPlace K) → Finset (New.FinPlace K)
  | [] => B
  | v :: vs => finiteOrbitUnion (B ∪ finitePlaceOrbit (F := F) v) vs

omit [IsGalois F K] [IsTotallyComplex K] in
theorem finiteOrbitUnion_stable : ∀ (vs : List (New.FinPlace K)) (B : Finset (New.FinPlace K))
    (_ : ∀ (g : K ≃ₐ[F] K) w, w ∈ B → g • w ∈ B) (g : K ≃ₐ[F] K) (w : New.FinPlace K),
    w ∈ finiteOrbitUnion (F := F) B vs → g • w ∈ finiteOrbitUnion (F := F) B vs
  | [], _, hB, g, w, hw => hB g w hw
  | v :: vs, B, hB, g, w, hw =>
    finiteOrbitUnion_stable vs (B ∪ finitePlaceOrbit (F := F) v)
      (finitePlaceOrbit_union_stable B v hB) g w hw

omit [IsGalois F K] [IsTotallyComplex K] in
theorem subset_finiteOrbitUnion : ∀ (vs : List (New.FinPlace K)) (B : Finset (New.FinPlace K)),
    B ⊆ finiteOrbitUnion (F := F) B vs
  | [], _ => Finset.Subset.refl _
  | v :: vs, B => Finset.subset_union_left.trans (subset_finiteOrbitUnion vs (B ∪ finitePlaceOrbit (F := F) v))

omit [IsGalois F K] [IsTotallyComplex K] in
theorem finitePlaceOrbit_subset_finiteOrbitUnion_cons (B : Finset (New.FinPlace K))
    (v : New.FinPlace K) (vs : List (New.FinPlace K)) :
    finitePlaceOrbit (F := F) v ⊆ finiteOrbitUnion (F := F) B (v :: vs) :=
  Finset.subset_union_right.trans (subset_finiteOrbitUnion (F := F) vs (B ∪ finitePlaceOrbit (F := F) v))

omit [IsGalois F K] [IsTotallyComplex K] in
/-- Every Galois-stable `D` containing a Galois-stable `B` decomposes `D \ B` into a list of
pairwise disjoint finite orbits whose union with `B` equals `D`. -/
theorem exists_finite_orbit_list {D : Finset (New.FinPlace K)}
    (hD : ∀ (g : K ≃ₐ[F] K) w, w ∈ D → g • w ∈ D) :
    ∀ (n : ℕ) (B : Finset (New.FinPlace K)),
      B ⊆ D → (D \ B).card = n → (∀ (g : K ≃ₐ[F] K) w, w ∈ B → g • w ∈ B) →
      ∃ vs : List (New.FinPlace K),
        FinOrbitsDisjoint (F := F) B vs ∧ finiteOrbitUnion (F := F) B vs = D := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B hBD hn hB
    by_cases hempty : D \ B = ∅
    · refine ⟨[], trivial, Finset.Subset.antisymm hBD fun x hx ↦ ?_⟩
      by_contra hxB
      have hmem : x ∈ D \ B := Finset.mem_sdiff.2 ⟨hx, hxB⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty x hmem
    · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hempty
      have hvD : v ∈ D := (Finset.mem_sdiff.1 hv).1
      have hvB : v ∉ B := (Finset.mem_sdiff.1 hv).2
      have hv_self : v ∈ finitePlaceOrbit (F := F) v :=
        Finset.mem_image.2 ⟨1, Finset.mem_univ _, one_smul _ _⟩
      have horb_D : finitePlaceOrbit (F := F) v ⊆ D := by
        intro w hw
        obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hw
        exact hD g v hvD
      have hdisj : Disjoint B (finitePlaceOrbit (F := F) v) :=
        Finset.disjoint_left.2 fun w hwB hwO ↦ by
          obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hwO
          exact hvB (by simpa using hB g⁻¹ (g • v) hwB)
      have hsub' : B ∪ finitePlaceOrbit (F := F) v ⊆ D := Finset.union_subset hBD horb_D
      have hlt : (D \ (B ∪ finitePlaceOrbit (F := F) v)).card < n := by
        rw [← hn]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl D) Finset.subset_union_left, fun heq ↦ ?_⟩)
        have h1 : v ∈ D \ (B ∪ finitePlaceOrbit (F := F) v) := heq ▸ hv
        exact (Finset.mem_sdiff.1 h1).2 (Finset.mem_union_right _ hv_self)
      obtain ⟨vs, hvs, hunion⟩ := ih _ hlt (B ∪ finitePlaceOrbit (F := F) v) hsub' rfl
        (finitePlaceOrbit_union_stable B v hB)
      exact ⟨v :: vs, ⟨hdisj, hvs⟩, hunion⟩

/-- **Iterated base-changed `E-RW` finite-place join:** for ANY commutative Galois group `G = K ≃ₐ[F] K`,
ANY list `vs` of disjoint finite orbits in `D \ B`, ANY elements `s i ∈ stabilizer G (Sum.inl vs[i])`,
and ANY `ℤ[G]`-algebra `R`, multiplying by `∏ i, ([s i] - 1)` carries
`fitt R (R ⊗[ℤ[G]] Nabla (markedFiniteSquare ... B))` into
`fitt R (R ⊗[ℤ[G]] Nabla (markedFiniteSquare ... (finiteOrbitUnion B vs)))`. -/
theorem mul_prod_sub_one_mem_fitt_markedFiniteSquare_list
    {D : Finset (New.FinPlace K)}
    (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (T : Set (New.FinPlace K)) (hT_fin : T.Finite)
    (hT : ∀ (g : K ≃ₐ[F] K) w, w ∈ T → g • w ∈ T)
    (hDT : Disjoint (D : Set (New.FinPlace K)) T)
    (hcomm : ∀ x y : K ≃ₐ[F] K, x * y = y * x) :
    letI : CommGroup (K ≃ₐ[F] K) :=
      { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
    ∀ (vs : List (New.FinPlace K)) (B : Finset (New.FinPlace K))
      (hB : ∀ (g : K ≃ₐ[F] K) w, w ∈ B → g • w ∈ B)
      (_ : FinOrbitsDisjoint (F := F) B vs)
      (hU : finiteOrbitUnion (F := F) B vs ⊆ D)
      (s : Fin vs.length → K ≃ₐ[F] K)
      (_ : ∀ i : Fin vs.length, s i ∈ MulAction.stabilizer (K ≃ₐ[F] K) (Sum.inl (vs.get i) : RWPlace K))
      {R : Type} [CommRing R] [Algebra ℤ[K ≃ₐ[F] K] R]
      [Module.Finite R (R ⊗[ℤ[K ≃ₐ[F] K]]
        Nabla (markedFiniteSquare (F := F) (Finset.univ : Finset (InfinitePlace K)) base T hB
          (fun _ _ _ ↦ Finset.mem_univ _) hT
          ((subset_finiteOrbitUnion (F := F) vs B).trans hU)))]
      [Module.Finite R (R ⊗[ℤ[K ≃ₐ[F] K]]
        Nabla (markedFiniteSquare (F := F) (Finset.univ : Finset (InfinitePlace K)) base T
          (finiteOrbitUnion_stable (F := F) vs B hB) (fun _ _ _ ↦ Finset.mem_univ _) hT hU))]
      {x : R},
      let allArch : Finset (InfinitePlace K) := Finset.univ
      let hA : ∀ (g : K ≃ₐ[F] K) w, w ∈ allArch → g • w ∈ allArch := fun _ _ _ ↦ Finset.mem_univ _
      x ∈ New.Selmer.fitt R (R ⊗[ℤ[K ≃ₐ[F] K]]
        Nabla (markedFiniteSquare (F := F) allArch base T hB hA hT
          ((subset_finiteOrbitUnion (F := F) vs B).trans hU))) →
      (∏ i : Fin vs.length, algebraMap ℤ[K ≃ₐ[F] K] R (MonoidAlgebra.of ℤ (K ≃ₐ[F] K) (s i) - 1)) * x ∈
        New.Selmer.fitt R (R ⊗[ℤ[K ≃ₐ[F] K]]
          Nabla (markedFiniteSquare (F := F) allArch base T
            (finiteOrbitUnion_stable (F := F) vs B hB) hA hT hU)) := by
  let : CommGroup (K ≃ₐ[F] K) :=
    { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
  intro vs
  induction vs with
  | nil =>
    intro B hB _ hU s _ R _ _ hf₁ hf₂ x allArch hA hx
    have hEq : hf₁ = hf₂ := Subsingleton.elim _ _
    subst hEq
    have hprod1 : (∏ i : Fin [].length,
        algebraMap ℤ[K ≃ₐ[F] K] R (MonoidAlgebra.of ℤ (K ≃ₐ[F] K) (s i) - 1)) = 1 :=
      Finset.prod_eq_one fun i _ ↦ Fin.elim0 i
    rw [hprod1, one_mul]
    exact hx
  | cons v vs ih =>
    intro B hB hd hU s hs R _ _ hf₁ hf₂ x allArch hA hx
    have hsub1 : B ∪ finitePlaceOrbit (F := F) v ⊆ D :=
      (subset_finiteOrbitUnion (F := F) vs (B ∪ finitePlaceOrbit (F := F) v)).trans hU
    have hBT : Disjoint (B : Set (New.FinPlace K)) T :=
      hDT.mono_left (Finset.coe_subset.2 ((subset_finiteOrbitUnion (F := F) (v :: vs) B).trans hU))
    have hMT : ∀ w ∈ finitePlaceOrbit (F := F) v, w ∉ T := fun w hw ↦
      Set.disjoint_left.1 hDT (hsub1 (Finset.mem_union_right _ hw))
    have hBM_T : Disjoint ((B ∪ finitePlaceOrbit (F := F) v : Finset (New.FinPlace K)) : Set (New.FinPlace K)) T :=
      hDT.mono_left (Finset.coe_subset.2 hsub1)
    let w₀ : InfinitePlace K := Classical.choice inferInstance
    let i₀m : (B ∪ finitePlaceOrbit (F := F) v : Finset (New.FinPlace K)) ⊕ (Finset.univ : Finset (InfinitePlace K)) :=
      Sum.inr ⟨w₀, Finset.mem_univ w₀⟩
    have hfinMidZ : Module.Finite ℤ (Nabla (markedFiniteSquare (F := F)
        (Finset.univ : Finset (InfinitePlace K)) base T
        (finitePlaceOrbit_union_stable B v hB) (fun _ _ _ ↦ Finset.mem_univ _) hT hsub1)) :=
      finite_nabla_markedFiniteSquare (F := F) (Finset.univ : Finset (InfinitePlace K)) base T
        (finitePlaceOrbit_union_stable B v hB) (fun _ _ _ ↦ Finset.mem_univ _) hT hsub1
        hBM_T hT_fin i₀m
    let _ : Module.Finite ℤ[K ≃ₐ[F] K] (Nabla (markedFiniteSquare (F := F)
        (Finset.univ : Finset (InfinitePlace K)) base T
        (finitePlaceOrbit_union_stable B v hB) (fun _ _ _ ↦ Finset.mem_univ _) hT hsub1)) :=
      Module.Finite.of_restrictScalars_finite ℤ _ _
    have hs0 : s 0 ∈ MulAction.stabilizer (K ≃ₐ[F] K)
        (markedFinitePlace (F := F) (Finset.univ : Finset (InfinitePlace K)) base hsub1
          (movedFiniteOrbit (F := F) (Finset.univ : Finset (InfinitePlace K)) v B)) := by
      obtain ⟨t, ht⟩ := exists_smul_eq_markedFinitePlace_moved (F := F)
        (Finset.univ : Finset (InfinitePlace K)) base v hsub1
      rw [← ht]
      change s 0 • (t • (Sum.inl v : RWPlace K)) = t • (Sum.inl v : RWPlace K)
      rw [← mul_smul, hcomm (s 0) t, mul_smul]
      exact congrArg (t • ·) (hs 0)
    have hstep := @sub_one_mul_mem_fitt_markedFiniteSquare_union_baseChange F K _ _ _ _ _ _ _
      B D base T hT_fin hB hT v hd.1 hBT hMT hsub1 hcomm (s 0) hs0 R _ _ hf₁ inferInstance x hx
    have htail := @ih (B ∪ finitePlaceOrbit (F := F) v) (finitePlaceOrbit_union_stable B v hB)
      hd.2 hU (fun i ↦ s i.succ) (fun i ↦ hs i.succ) R _ _ inferInstance hf₂ _ hstep
    have hprod_eq :
        (∏ i : Fin (v :: vs).length, algebraMap ℤ[K ≃ₐ[F] K] R (MonoidAlgebra.of ℤ (K ≃ₐ[F] K) (s i) - 1)) * x =
          (∏ i : Fin vs.length, algebraMap ℤ[K ≃ₐ[F] K] R (MonoidAlgebra.of ℤ (K ≃ₐ[F] K) (s i.succ) - 1)) *
            (algebraMap ℤ[K ≃ₐ[F] K] R (MonoidAlgebra.of ℤ (K ≃ₐ[F] K) (s 0) - 1) * x) := by
      change (∏ i : Fin (vs.length + 1),
          algebraMap ℤ[K ≃ₐ[F] K] R (MonoidAlgebra.of ℤ (K ≃ₐ[F] K) (s i) - 1)) * x = _
      rw [Fin.prod_univ_succ]
      ring
    rw [hprod_eq]
    exact htail

/-- **Iterated `E-RW` finite-place join into the full `D`-cone Fitting ideal (over any `ℤ[G]`-algebra `R`).** -/
theorem mul_prod_sub_one_mem_fitt_markedFiniteSquare_full
    {D : Finset (New.FinPlace K)}
    (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (T : Set (New.FinPlace K)) (hT_fin : T.Finite)
    (hD : ∀ (g : K ≃ₐ[F] K) w, w ∈ D → g • w ∈ D)
    (hT : ∀ (g : K ≃ₐ[F] K) w, w ∈ T → g • w ∈ T)
    (hDT : Disjoint (D : Set (New.FinPlace K)) T)
    (hcomm : ∀ x y : K ≃ₐ[F] K, x * y = y * x)
    (vs : List (New.FinPlace K)) (B : Finset (New.FinPlace K))
    (hB : ∀ (g : K ≃ₐ[F] K) w, w ∈ B → g • w ∈ B)
    (hBD : B ⊆ D)
    (hd : FinOrbitsDisjoint (F := F) B vs)
    (hunion : finiteOrbitUnion (F := F) B vs = D)
    (s : Fin vs.length → K ≃ₐ[F] K)
    (hs : ∀ i : Fin vs.length, s i ∈ MulAction.stabilizer (K ≃ₐ[F] K) (Sum.inl (vs.get i) : RWPlace K)) :
    let allArch : Finset (InfinitePlace K) := Finset.univ
    let hA : ∀ (g : K ≃ₐ[F] K) w, w ∈ allArch → g • w ∈ allArch := fun _ _ _ ↦ Finset.mem_univ _
    let M_B := Nabla (markedFiniteSquare (F := F) allArch base T hB hA hT hBD)
    let M_D := Nabla (markedFiniteSquare (F := F) allArch base T hD hA hT (Finset.Subset.refl D))
    letI : CommGroup (K ≃ₐ[F] K) :=
      { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
    ∀ {R : Type} [CommRing R] [Algebra ℤ[K ≃ₐ[F] K] R]
      [Module.Finite R (R ⊗[ℤ[K ≃ₐ[F] K]] M_B)] {x y : R},
      x ∈ New.Selmer.fitt R (R ⊗[ℤ[K ≃ₐ[F] K]] M_B) →
      (∏ i : Fin vs.length, algebraMap ℤ[K ≃ₐ[F] K] R (MonoidAlgebra.of ℤ (K ≃ₐ[F] K) (s i) - 1)) * x = y →
      ∃ hfD : Module.Finite R (R ⊗[ℤ[K ≃ₐ[F] K]] M_D),
        haveI := hfD
        y ∈ New.Selmer.fitt R (R ⊗[ℤ[K ≃ₐ[F] K]] M_D) := by
  intro allArch hA M_B M_D
  let : CommGroup (K ≃ₐ[F] K) :=
    { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
  intro R _ _ hfB x y hx hxy
  have hU_sub : finiteOrbitUnion (F := F) B vs ⊆ D := hunion.subset
  have hU_T : Disjoint ((finiteOrbitUnion (F := F) B vs : Finset (New.FinPlace K)) : Set (New.FinPlace K)) T := by
    rw [hunion]; exact hDT
  let w₀ : InfinitePlace K := Classical.choice inferInstance
  let i₀U : (finiteOrbitUnion (F := F) B vs : Finset (New.FinPlace K)) ⊕ (Finset.univ : Finset (InfinitePlace K)) :=
    Sum.inr ⟨w₀, Finset.mem_univ w₀⟩
  have hfinUZ : Module.Finite ℤ (Nabla (markedFiniteSquare (F := F) (Finset.univ : Finset (InfinitePlace K)) base T
      (finiteOrbitUnion_stable (F := F) vs B hB) (fun _ _ _ ↦ Finset.mem_univ _) hT hU_sub)) :=
    finite_nabla_markedFiniteSquare (F := F) (Finset.univ : Finset (InfinitePlace K)) base T
      (finiteOrbitUnion_stable (F := F) vs B hB) (fun _ _ _ ↦ Finset.mem_univ _) hT hU_sub hU_T hT_fin i₀U
  let _ : Module.Finite ℤ[K ≃ₐ[F] K] (Nabla (markedFiniteSquare (F := F) (Finset.univ : Finset (InfinitePlace K)) base T
      (finiteOrbitUnion_stable (F := F) vs B hB) (fun _ _ _ ↦ Finset.mem_univ _) hT hU_sub)) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  have hfinUA : Module.Finite R (R ⊗[ℤ[K ≃ₐ[F] K]]
      Nabla (markedFiniteSquare (F := F) (Finset.univ : Finset (InfinitePlace K)) base T
        (finiteOrbitUnion_stable (F := F) vs B hB) (fun _ _ _ ↦ Finset.mem_univ _) hT hU_sub)) :=
    inferInstance
  have hfinDZ : Module.Finite ℤ M_D :=
    finite_nabla_markedFiniteSquare (F := F) (Finset.univ : Finset (InfinitePlace K)) base T
      hD (fun _ _ _ ↦ Finset.mem_univ _) hT (Finset.Subset.refl D) hDT hT_fin base
  let _ : Module.Finite ℤ[K ≃ₐ[F] K] M_D :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  have hfinDA : Module.Finite R (R ⊗[ℤ[K ≃ₐ[F] K]] M_D) := inferInstance
  have hmem := @mul_prod_sub_one_mem_fitt_markedFiniteSquare_list F K _ _ _ _ _ _ _ D
    base T hT_fin hT hDT hcomm vs B hB hd hU_sub s hs R _ _ hfB hfinUA x hx
  have hmem_D := @mem_fitt_markedFiniteSquare_of_eq F K _ _ _ _ _ _ _ _ _ D hunion
    base T (finiteOrbitUnion_stable (F := F) vs B hB) hD hT hU_sub (Finset.Subset.refl D) hcomm
    R _ _ hfinUA hfinDA _ hmem
  rw [hxy] at hmem_D
  exact ⟨hfinDA, hmem_D⟩

/-- **General-CM iterated `E-RW` finite-place join & minus-cone annihilation:**
for ANY finite abelian Galois CM extension `K / F`, ANY Galois-stable `B ⊆ D` with `D` disjoint
from finite `T`, ANY list `vs` of disjoint finite orbits covering `D \ B` (`finiteOrbitUnion B vs = D`),
ANY `s i ∈ stabilizer G (Sum.inl vs[i])`, and ANY `c : K ≃ₐ[F] K`:
if `x ∈ fitt A (A ⊗[ℤ[G]] Nabla (markedFiniteSquare ... B))` (over `A = minusGroupRing ℤ_[2] G c`)
and `(∏ i, ([s i] - 1)) * x = algebraMap ℤ[G] A r`, then `r` annihilates the full `D`-cone
`ℤ_[2] ⊗ (M_D ⧸ normImage c M_D)` on `markedFiniteSquare ... (Finset.Subset.refl D)`! -/
theorem mul_prod_sub_one_kills_markedFiniteSquare
    {D : Finset (New.FinPlace K)}
    (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (T : Set (New.FinPlace K)) (hT_fin : T.Finite)
    (hD : ∀ (g : K ≃ₐ[F] K) w, w ∈ D → g • w ∈ D)
    (hT : ∀ (g : K ≃ₐ[F] K) w, w ∈ T → g • w ∈ T)
    (hDT : Disjoint (D : Set (New.FinPlace K)) T)
    (hcomm : ∀ x y : K ≃ₐ[F] K, x * y = y * x)
    (c : K ≃ₐ[F] K)
    (vs : List (New.FinPlace K)) (B : Finset (New.FinPlace K))
    (hB : ∀ (g : K ≃ₐ[F] K) w, w ∈ B → g • w ∈ B)
    (hBD : B ⊆ D)
    (hd : FinOrbitsDisjoint (F := F) B vs)
    (hunion : finiteOrbitUnion (F := F) B vs = D)
    (s : Fin vs.length → K ≃ₐ[F] K)
    (hs : ∀ i : Fin vs.length, s i ∈ MulAction.stabilizer (K ≃ₐ[F] K) (Sum.inl (vs.get i) : RWPlace K)) :
    let allArch : Finset (InfinitePlace K) := Finset.univ
    let hA : ∀ (g : K ≃ₐ[F] K) w, w ∈ allArch → g • w ∈ allArch := fun _ _ _ ↦ Finset.mem_univ _
    let M_B := Nabla (markedFiniteSquare (F := F) allArch base T hB hA hT hBD)
    let M_D := Nabla (markedFiniteSquare (F := F) allArch base T hD hA hT (Finset.Subset.refl D))
    letI : CommGroup (K ≃ₐ[F] K) :=
      { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
    letI : Algebra ℤ[K ≃ₐ[F] K] (minusGroupRing ℤ_[2] (K ≃ₐ[F] K) c) := minusScalarAlgebra ℤ_[2] c
    let A := minusGroupRing ℤ_[2] (K ≃ₐ[F] K) c
    ∀ [Module.Finite A (A ⊗[ℤ[K ≃ₐ[F] K]] M_B)] {x : A} (r : ℤ[K ≃ₐ[F] K]),
      x ∈ New.Selmer.fitt A (A ⊗[ℤ[K ≃ₐ[F] K]] M_B) →
      (∏ i : Fin vs.length, algebraMap ℤ[K ≃ₐ[F] K] A (MonoidAlgebra.of ℤ (K ≃ₐ[F] K) (s i) - 1)) * x =
        algebraMap ℤ[K ≃ₐ[F] K] A r →
      ∀ t : M_D, (1 : ℤ_[2]) ⊗ₜ[ℤ] (Submodule.Quotient.mk (r • t) :
        M_D ⧸ normImage c M_D) = 0 := by
  intro allArch hA M_B M_D
  let : CommGroup (K ≃ₐ[F] K) :=
    { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
  let : Algebra ℤ[K ≃ₐ[F] K] (minusGroupRing ℤ_[2] (K ≃ₐ[F] K) c) := minusScalarAlgebra ℤ_[2] c
  intro A hfB x r hx hr
  obtain ⟨hfinDA, hmem_D⟩ := @mul_prod_sub_one_mem_fitt_markedFiniteSquare_full F K _ _ _ _ _ _ _ D
    base T hT_fin hD hT hDT hcomm vs B hB hBD hd hunion s hs A _ _ hfB x _ hx hr
  exact @minus_tmul_eq_zero_of_mem_fitt (K ≃ₐ[F] K) _ ℤ_[2] _ c M_D _ _ hfinDA r hmem_D

/-- **General-CM iterated `E-RW` finite-place join & annihilation directly on `AssembledModule`:**
same hypotheses as `mul_prod_sub_one_kills_markedFiniteSquare`, with zero `let`-binders in front of
the premise so concrete layer call sites unify syntactically with zero `whnf` blowup. -/
theorem mul_prod_sub_one_kills_localGlobal
    {D : Finset (New.FinPlace K)}
    (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (T : Set (New.FinPlace K)) (hT_fin : T.Finite)
    (hD : ∀ (g : K ≃ₐ[F] K) w, w ∈ D → g • w ∈ D)
    (hT : ∀ (g : K ≃ₐ[F] K) w, w ∈ T → g • w ∈ T)
    (hDT : Disjoint (D : Set (New.FinPlace K)) T)
    (hcomm : ∀ x y : K ≃ₐ[F] K, x * y = y * x)
    (c : K ≃ₐ[F] K)
    (B : Finset (New.FinPlace K))
    (hB : ∀ (g : K ≃ₐ[F] K) w, w ∈ B → g • w ∈ B)
    (hBD : B ⊆ D)
    (r : ℤ[K ≃ₐ[F] K])
    (hpre :
      let M_B := Nabla (markedFiniteSquare (F := F) (Finset.univ : Finset (InfinitePlace K)) base T hB
        (fun _ _ _ ↦ Finset.mem_univ _) hT hBD);
      letI : CommGroup (K ≃ₐ[F] K) :=
        { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm };
      letI : Algebra ℤ[K ≃ₐ[F] K] (minusGroupRing ℤ_[2] (K ≃ₐ[F] K) c) := minusScalarAlgebra ℤ_[2] c;
      ∃ (vs : List (New.FinPlace K)) (_ : FinOrbitsDisjoint (F := F) B vs)
        (_ : finiteOrbitUnion (F := F) B vs = D)
        (s : Fin vs.length → K ≃ₐ[F] K)
        (_ : ∀ i : Fin vs.length, s i ∈ MulAction.stabilizer (K ≃ₐ[F] K) (Sum.inl (vs.get i) : RWPlace K))
        (hfB : Module.Finite (minusGroupRing ℤ_[2] (K ≃ₐ[F] K) c)
          (minusGroupRing ℤ_[2] (K ≃ₐ[F] K) c ⊗[ℤ[K ≃ₐ[F] K]] M_B))
        (x : minusGroupRing ℤ_[2] (K ≃ₐ[F] K) c),
        haveI := hfB
        x ∈ New.Selmer.fitt (minusGroupRing ℤ_[2] (K ≃ₐ[F] K) c)
          (minusGroupRing ℤ_[2] (K ≃ₐ[F] K) c ⊗[ℤ[K ≃ₐ[F] K]] M_B) ∧
        (∏ i : Fin vs.length, algebraMap ℤ[K ≃ₐ[F] K] (minusGroupRing ℤ_[2] (K ≃ₐ[F] K) c)
            (MonoidAlgebra.of ℤ (K ≃ₐ[F] K) (s i) - 1)) * x =
          algebraMap ℤ[K ≃ₐ[F] K] (minusGroupRing ℤ_[2] (K ≃ₐ[F] K) c) r) :
    ∀ t : AssembledModule (globalFundamentalCocycle F K)
        (orbitDecomposition (F := F) D (Finset.univ : Finset (InfinitePlace K)) base)
        (fun j ↦ localFundamentalCocycle F (orbitPlace (F := F) D (Finset.univ : Finset (InfinitePlace K)) base j))
        (orbitEmbedding (F := F) D (Finset.univ : Finset (InfinitePlace K)) base)
        (fun j ↦ compatible_localFundamentalCocycle_globalFundamentalCocycle F
          (orbitPlace (F := F) D (Finset.univ : Finset (InfinitePlace K)) base j))
        (localizedResidualCoefficient D (Finset.univ : Finset (InfinitePlace K)) T hD
          (fun _ _ _ ↦ Finset.mem_univ _) hT (fun v _ ↦ IsTotallyComplex.isComplex v)),
      (1 : ℤ_[2]) ⊗ₜ[ℤ] (Submodule.Quotient.mk (r • t) :
        AssembledModule (globalFundamentalCocycle F K)
          (orbitDecomposition (F := F) D (Finset.univ : Finset (InfinitePlace K)) base)
          (fun j ↦ localFundamentalCocycle F (orbitPlace (F := F) D (Finset.univ : Finset (InfinitePlace K)) base j))
          (orbitEmbedding (F := F) D (Finset.univ : Finset (InfinitePlace K)) base)
          (fun j ↦ compatible_localFundamentalCocycle_globalFundamentalCocycle F
            (orbitPlace (F := F) D (Finset.univ : Finset (InfinitePlace K)) base j))
          (localizedResidualCoefficient D (Finset.univ : Finset (InfinitePlace K)) T hD
            (fun _ _ _ ↦ Finset.mem_univ _) hT (fun v _ ↦ IsTotallyComplex.isComplex v)) ⧸
          normImage c _) = 0 := by
  have hkills :
      let M_D := Nabla (markedFiniteSquare (F := F) (Finset.univ : Finset (InfinitePlace K)) base T hD
        (fun _ _ _ ↦ Finset.mem_univ _) hT (Finset.Subset.refl D))
      ∀ t : M_D, (1 : ℤ_[2]) ⊗ₜ[ℤ] (Submodule.Quotient.mk (r • t) :
        M_D ⧸ normImage c M_D) = 0 := by
    let : CommGroup (K ≃ₐ[F] K) :=
      { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
    let : Algebra ℤ[K ≃ₐ[F] K] (minusGroupRing ℤ_[2] (K ≃ₐ[F] K) c) := minusScalarAlgebra ℤ_[2] c
    obtain ⟨vs, hd, hunion, s, hs, hfB, x, hx, hr⟩ := hpre
    exact @mul_prod_sub_one_kills_markedFiniteSquare F K _ _ _ _ _ _ _ D
      base T hT_fin hD hT hDT hcomm c vs B hB hBD hd hunion s hs hfB x r hx hr
  exact kills_localGlobal_of_kills_markedFull (F := F) (K := K) base T hD hT c r hkills

/-- **Integral `ℤ[G]` iterated `E-RW` finite-place join (`markedFiniteSquare ... B` → `markedArchSquare D`):**
`Ideal.span {∏ i, ([s i] - 1)} * fitt ℤ[G] M_B ≤ fitt ℤ[G] (Nabla (markedArchSquare D ...))`,
bridging `markedFiniteSquare ... (Finset.Subset.refl D) = markedArchSquare D ...` on abstract `(F, K)`
via `markedFiniteSquare_full` so layer call sites consume `markedArchSquare_full_layer` directly
without unfolding `includeFiniteOrbit` on `layerField 2 E b`. -/
theorem prod_sub_one_mul_fitt_markedFiniteSquare_le_int
    {D : Finset (New.FinPlace K)}
    (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (T : Set (New.FinPlace K)) (hT_fin : T.Finite)
    (hD : ∀ (g : K ≃ₐ[F] K) w, w ∈ D → g • w ∈ D)
    (hT : ∀ (g : K ≃ₐ[F] K) w, w ∈ T → g • w ∈ T)
    (hDT : Disjoint (D : Set (New.FinPlace K)) T)
    (hcomm : ∀ x y : K ≃ₐ[F] K, x * y = y * x)
    (vs : List (New.FinPlace K)) (B : Finset (New.FinPlace K))
    (hB : ∀ (g : K ≃ₐ[F] K) w, w ∈ B → g • w ∈ B)
    (hBD : B ⊆ D)
    (hd : FinOrbitsDisjoint (F := F) B vs)
    (hunion : finiteOrbitUnion (F := F) B vs = D)
    (s : Fin vs.length → K ≃ₐ[F] K)
    (hs : ∀ i : Fin vs.length, s i ∈ MulAction.stabilizer (K ≃ₐ[F] K) (Sum.inl (vs.get i) : RWPlace K)) :
    letI : CommGroup (K ≃ₐ[F] K) :=
      { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
    ∀ [Module.Finite ℤ[K ≃ₐ[F] K]
        (Nabla (markedFiniteSquare (F := F) (Finset.univ : Finset (InfinitePlace K)) base T hB
          (fun _ _ _ ↦ Finset.mem_univ _) hT hBD))]
      [Module.Finite ℤ[K ≃ₐ[F] K]
        (Nabla (markedArchSquare (F := F) D base (Finset.univ : Finset (InfinitePlace K)) T hD
          (fun _ _ _ ↦ Finset.mem_univ _) hT))],
      Ideal.span {∏ i : Fin vs.length, (MonoidAlgebra.of ℤ (K ≃ₐ[F] K) (s i) - 1)} *
        New.Selmer.fitt ℤ[K ≃ₐ[F] K]
          (Nabla (markedFiniteSquare (F := F) (Finset.univ : Finset (InfinitePlace K)) base T hB
            (fun _ _ _ ↦ Finset.mem_univ _) hT hBD)) ≤
      New.Selmer.fitt ℤ[K ≃ₐ[F] K]
        (Nabla (markedArchSquare (F := F) D base (Finset.univ : Finset (InfinitePlace K)) T hD
          (fun _ _ _ ↦ Finset.mem_univ _) hT)) := by
  let : CommGroup (K ≃ₐ[F] K) :=
    { (inferInstance : Group (K ≃ₐ[F] K)) with mul_comm := hcomm }
  intro hfB hfD
  let M_B := Nabla (markedFiniteSquare (F := F) (Finset.univ : Finset (InfinitePlace K)) base T hB
    (fun _ _ _ ↦ Finset.mem_univ _) hT hBD)
  let M_D := Nabla (markedFiniteSquare (F := F) (Finset.univ : Finset (InfinitePlace K)) base T hD
    (fun _ _ _ ↦ Finset.mem_univ _) hT (Finset.Subset.refl D))
  have hfinDZ : Module.Finite ℤ M_D :=
    finite_nabla_markedFiniteSquare (F := F) (Finset.univ : Finset (InfinitePlace K)) base T
      hD (fun _ _ _ ↦ Finset.mem_univ _) hT (Finset.Subset.refl D) hDT hT_fin base
  let _ : Module.Finite ℤ[K ≃ₐ[F] K] M_D := Module.Finite.of_restrictScalars_finite ℤ _ _
  have hle_fin :
      Ideal.span {∏ i : Fin vs.length, (MonoidAlgebra.of ℤ (K ≃ₐ[F] K) (s i) - 1)} *
        New.Selmer.fitt ℤ[K ≃ₐ[F] K] M_B ≤
      New.Selmer.fitt ℤ[K ≃ₐ[F] K] M_D := by
    rw [Ideal.mul_le]
    intro a ha y hy
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
    have h1 : (∏ i : Fin vs.length, (MonoidAlgebra.of ℤ (K ≃ₐ[F] K) (s i) - 1)) * y ∈
        New.Selmer.fitt ℤ[K ≃ₐ[F] K] M_D := by
      have hbcB : New.Selmer.fitt ℤ[K ≃ₐ[F] K] (ℤ[K ≃ₐ[F] K] ⊗[ℤ[K ≃ₐ[F] K]] M_B) =
          New.Selmer.fitt ℤ[K ≃ₐ[F] K] M_B := by
        rw [New.Selmer.fitt_baseChange (R := ℤ[K ≃ₐ[F] K]) (R' := ℤ[K ≃ₐ[F] K]) (M := M_B),
          Algebra.algebraMap_self, Ideal.map_id]
      have hbcD : New.Selmer.fitt ℤ[K ≃ₐ[F] K] (ℤ[K ≃ₐ[F] K] ⊗[ℤ[K ≃ₐ[F] K]] M_D) =
          New.Selmer.fitt ℤ[K ≃ₐ[F] K] M_D := by
        rw [New.Selmer.fitt_baseChange (R := ℤ[K ≃ₐ[F] K]) (R' := ℤ[K ≃ₐ[F] K]) (M := M_D),
          Algebra.algebraMap_self, Ideal.map_id]
      have hy' : y ∈ New.Selmer.fitt ℤ[K ≃ₐ[F] K] (ℤ[K ≃ₐ[F] K] ⊗[ℤ[K ≃ₐ[F] K]] M_B) := by
        rwa [hbcB]
      obtain ⟨hfD', hmem⟩ := @mul_prod_sub_one_mem_fitt_markedFiniteSquare_full F K _ _ _ _ _ _ _ D
        base T hT_fin hD hT hDT hcomm vs B hB hBD hd hunion s hs ℤ[K ≃ₐ[F] K] _ _ inferInstance
        y _ hy' rfl
      have hmem' : (∏ i : Fin vs.length, (MonoidAlgebra.of ℤ (K ≃ₐ[F] K) (s i) - 1)) * y ∈
          @New.Selmer.fitt ℤ[K ≃ₐ[F] K] _ (ℤ[K ≃ₐ[F] K] ⊗[ℤ[K ≃ₐ[F] K]] M_D) _ _ hfD' := by
        simpa only [Algebra.algebraMap_self, RingHom.id_apply] using hmem
      have hmem'' : (∏ i : Fin vs.length, (MonoidAlgebra.of ℤ (K ≃ₐ[F] K) (s i) - 1)) * y ∈
          New.Selmer.fitt ℤ[K ≃ₐ[F] K] (ℤ[K ≃ₐ[F] K] ⊗[ℤ[K ≃ₐ[F] K]] M_D) := by
        have hEq : hfD' = (inferInstance : Module.Finite ℤ[K ≃ₐ[F] K] (ℤ[K ≃ₐ[F] K] ⊗[ℤ[K ≃ₐ[F] K]] M_D)) :=
          Subsingleton.elim _ _
        exact hEq ▸ hmem'
      rwa [hbcD] at hmem''
    rw [mul_comm _ c, mul_assoc]
    exact Ideal.mul_mem_left _ c h1
  have hfin_eq :
      New.Selmer.fitt ℤ[K ≃ₐ[F] K] M_D =
        New.Selmer.fitt ℤ[K ≃ₐ[F] K]
          (Nabla (markedArchSquare (F := F) D base (Finset.univ : Finset (InfinitePlace K)) T hD
            (fun _ _ _ ↦ Finset.mem_univ _) hT)) := by
    have : (inferInstance : Module.Finite ℤ[K ≃ₐ[F] K] M_D) = hfD := Subsingleton.elim _ _
    exact congrArg (fun hf ↦ @New.Selmer.fitt ℤ[K ≃ₐ[F] K] _ M_D _ _ hf) this
  exact hfin_eq ▸ hle_fin

end FinitePlaceJoinBaseChange

section DyadicMarkedEmptyCaller

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
attribute [local instance] layerRosterDyadicPrime layerRosterBaseAlgebra
variable (b : ℕ)
local notation "realBase" => maximalRealSubfield E
local notation "H" => New.OddPart.layerField 2 E b
local notation "GalH" => H ≃ₐ[realBase] H
local notation "conj" => layerAction (ℓ := 2) (E := E) b (1 : Gal(New.Ω / E)) true
local notation "dyadic" => dyadicPlaces (E := E) b
local notation "allArch" => (Finset.univ : Finset (InfinitePlace H))
local notation "i₀" => (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b)
  (Finset.mem_univ _) : allArch) : dyadic ⊕ allArch)
private local instance instMEDIsGalois : IsGalois realBase H :=
  isGalois_layer_over_real (ℓ := 2) (E := E) b
attribute [local instance] layerRosterCommGroup
attribute [local instance] layerRosterOldUpperAdd layerRosterOldUpperModule
attribute [local instance] layerRosterOldLowerAdd layerRosterOldLowerModule
local notation "A" => minusGroupRing ℤ_[2] GalH conj
private local instance instMEDMinusAlg : Algebra ℤ[GalH] A := minusScalarAlgebra ℤ_[2] conj

omit [IsCMField E] in
private lemma layerEmptyFin_stable (g : GalH) (w : New.FinPlace H) (hw : w ∈ (∅ : Finset (New.FinPlace H))) :
    g • w ∈ (∅ : Finset (New.FinPlace H)) :=
  absurd hw (Finset.notMem_empty w)

local notation "markedEmpty(" q ")" =>
  markedFiniteSquare (F := realBase) (B := ∅) (D := dyadic) allArch i₀
    (New.OddPart.layerPlacesAbove 2 E b q)
    (layerEmptyFin_stable (E := E) b) (fun _ _ _ ↦ Finset.mem_univ _)
    (layerSmoothing_stable (E := E) b q) (Finset.empty_subset dyadic)

/-- **Exact `ℤ_[2]`-length equality on `E-RW`'s canonical `B = ∅` `markedFiniteSquare`
(ZERO `hS2` assumption — nonvacuous on EVERY physical stage `P.E s`!):**
for EVERY CM field `E`, depth `b`, `IsRelSymbol 2 E η`, smoothing prime `prime` with `η prime ≠ 0`
and residue char `> [E⁺ : ℚ] + 1`, and ANY `θ_empty : (ZMod (2^b))ˣ × ℤˣ → ℤ` whose odd-character
sums equal `(1 - χ_ψ(prime) * prime.q) * L_{E⁺}(0, ψ)`:
`A ⧸ (inverseClassTheta b θ_empty)` has finite `ℤ_[2]`-length EQUAL to
`Module.length ℤ_[2] (A ⊗[ℤ[GalH]] Nabla (markedEmpty(prime)))`. -/
theorem dyadic_length_markedEmpty_eq_theta
    (prime : New.FinPlace realBase)
    {η : Ideal (𝓞 realBase) →* ℤ}
    (hη : New.OddPart.IsRelSymbol 2 E η)
    (hηq : η prime.asIdeal ≠ 0)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 realBase) ∈ prime.asIdeal →
      Module.finrank ℚ realBase + 1 < r)
    (θ_empty : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ)
    (hθ_eval :
      let U := layerPlusSubgroup 2 E b
      let c := layerPlusConj 2 E b
      let _ : Finite (Gal(New.Ω / realBase) ⧸ U.toSubgroup) :=
        U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
      let _ : Fintype (Gal(New.Ω / realBase) ⧸ U.toSubgroup) := Fintype.ofFinite _
      ∀ (ψ : (Gal(New.Ω / realBase) ⧸ U.toSubgroup) →* Multiplicative New.QZ), ψ c ≠ 1 →
        (∑ g : Gal(New.Ω / realBase) ⧸ U.toSubgroup,
          (New.qzToComplex (ψ g) : ℂ) * (θ_empty (layerPlusEmb 2 E b g) : ℂ)) =
        (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) prime.asIdeal * (prime.q : ℂ)) *
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0) :
    Module.length ℤ_[2] (A ⧸ Ideal.span {algebraMap ℤ[GalH] A (inverseClassTheta (E := E) b θ_empty)}) ≠ ⊤ ∧
      Module.length ℤ_[2] (A ⊗[ℤ[GalH]] Nabla (markedEmpty(prime))) =
        Module.length ℤ_[2] (A ⧸ Ideal.span {algebraMap ℤ[GalH] A (inverseClassTheta (E := E) b θ_empty)}) := by
  let M₀ := Nabla (markedEmpty(prime))
  let thetaA : A := algebraMap ℤ[GalH] A (inverseClassTheta (E := E) b θ_empty)
  let : NeZero (2 ^ b) := ⟨pow_ne_zero b Nat.prime_two.ne_zero⟩
  let cyc := New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (2 ^ b)
  let _ : Fintype cyc.range := Fintype.ofFinite cyc.range
  let U := layerPlusSubgroup 2 E b
  let c := layerPlusConj 2 E b
  let _ : Finite (Gal(New.Ω / realBase) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
  let _ : Fintype (Gal(New.Ω / realBase) ⧸ U.toSubgroup) := Fintype.ofFinite _
  let _ : Fintype ((Gal(New.Ω / realBase) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
  let _ : Fintype (cyc.range →* Multiplicative New.QZ) := Fintype.ofFinite _
  let eA : A ≃ₐ[ℤ_[2]] MonoidAlgebra ℤ_[2] cyc.range :=
    minusGroupRingLayerEquivCyc (ℓ := 2) (E := E) ℤ_[2] b
  let xZ : MonoidAlgebra ℤ cyc.range :=
    New.OddPart.groupRingInvolution ℤ cyc.range
      (New.OddPart.stickelbergerElemSharpR (R := ℤ) (G := cyc.range)
        fun a ↦ θ_empty (a.1, 1) - θ_empty (-a.1, -1))
  have heA_theta : eA thetaA = MonoidAlgebra.mapRingHom cyc.range (Int.castRingHom ℤ_[2]) xZ := by
    have h1 := minusGroupRingLayerEquivCyc_inverseClassTheta_two (E := E) ℤ_[2] b θ_empty
    change eA (algebraMap ℤ[GalH] A (inverseClassTheta (E := E) b θ_empty)) = _
    rw [h1]
    simp only [xZ, New.OddPart.groupRingInvolution_stickelbergerElemSharpR]
    unfold New.OddPart.stickelbergerElemR
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [MonoidAlgebra.mapRingHom_single]
    simp
  have hnorm_abs : ((Algebra.norm ℤ xZ).natAbs : ℝ) = (Nat.card (M₀ ⧸ normImage conj M₀) : ℝ) := by
    have h1 : ((Algebra.norm ℤ xZ).natAbs : ℝ) = ‖((Algebra.norm ℤ xZ : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [h1, algebraNorm_monoidAlgebra_int_eq_prod_chars xZ]
    have hcoeff_xZ (a : cyc.range) : xZ.coeff a = θ_empty ((a⁻¹).1, 1) - θ_empty (-(a⁻¹).1, -1) := by
      have h2 : xZ = New.OddPart.stickelbergerElemR fun g : cyc.range ↦ θ_empty (g.1, 1) - θ_empty (-g.1, -1) :=
        New.OddPart.groupRingInvolution_stickelbergerElemSharpR _
      rw [h2]
      simpa using New.OddPart.stickelbergerElemR_coeff_inv (R := ℤ)
        (fun g : cyc.range ↦ θ_empty (g.1, 1) - θ_empty (-g.1, -1)) a⁻¹
    have hsum_chi (χ : cyc.range →* Multiplicative New.QZ) :
        (∑ a : cyc.range, (New.qzToComplex (χ a) : ℂ) * (xZ.coeff a : ℂ)) =
          ∑ a : cyc.range, (New.qzToComplex (χ⁻¹ a) : ℂ) * ((θ_empty (a.1, 1) - θ_empty (-a.1, -1) : ℤ) : ℂ) := by
      refine Fintype.sum_equiv (Equiv.inv cyc.range) _ _ fun a ↦ ?_
      rw [hcoeff_xZ]
      simp [Equiv.inv_apply]
    simp_rw [hsum_chi]
    rw [Fintype.prod_equiv (Equiv.inv (cyc.range →* Multiplicative New.QZ)) _
      (fun χ : cyc.range →* Multiplicative New.QZ ↦
        ∑ a : cyc.range, (New.qzToComplex (χ a) : ℂ) * ((θ_empty (a.1, 1) - θ_empty (-a.1, -1) : ℤ) : ℂ))
      fun χ ↦ by simp]
    let eOdd := oddCharEquivCycChar (ℓ := 2) (E := E) b
    rw [← Fintype.prod_equiv eOdd _ _ fun _ ↦ rfl]
    have hprod_sub :
        (∏ ψ : {ψ : (Gal(New.Ω / realBase) ⧸ U.toSubgroup) →* Multiplicative New.QZ // ψ c ≠ 1},
          ∑ a : cyc.range, (New.qzToComplex (eOdd ψ a) : ℂ) *
            ((θ_empty (a.1, 1) - θ_empty (-a.1, -1) : ℤ) : ℂ)) =
        ∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / realBase) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ((1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) prime.asIdeal * (prime.q : ℂ)) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0) := by
      refine Finset.prod_bij (fun ψ _ ↦ ψ.1)
        (fun ψ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, ψ.2⟩)
        (fun ψ₁ _ ψ₂ _ heq ↦ Subtype.ext heq)
        (fun ψ hψ ↦ ⟨⟨ψ, (Finset.mem_filter.1 hψ).2⟩, Finset.mem_univ _, rfl⟩)
        (fun ψ _ ↦ ?_)
      rw [sum_qzToComplex_cyc_signed_eq_layerPlus (ℓ := 2) (E := E) b θ_empty ψ.1 ψ.2]
      exact hθ_eval ψ.1 ψ.2
    rw [hprod_sub]
    exact norm_prod_odd_smoothed_empty_L_zero_eq_card_layer_markedFiniteSquare b prime hη hηq hchar
  have hnorm_nat : (Algebra.norm ℤ xZ).natAbs = Nat.card (M₀ ⧸ normImage conj M₀) := by
    exact_mod_cast hnorm_abs
  have hfin_M : Finite (M₀ ⧸ normImage conj M₀) := by
    have hc_eq : conj = cmConjugation realBase H := AlgEquiv.ext (New.OddPart.twistAutLayerField_star b)
    exact Eq.mpr (congrArg (fun g ↦ Finite (M₀ ⧸ normImage g M₀)) hc_eq)
      (markedFiniteSquare_minus_finite_and_card_eq (F := realBase) (K := H) (B := ∅) (D := dyadic)
        i₀ (New.OddPart.layerPlacesAbove 2 E b prime) (New.OddPart.finite_layerPlacesAbove b prime)
        (layerEmptyFin_stable (E := E) b) (fun _ hv ↦ (Finset.notMem_empty _ hv).elim)
        (layerSmoothing_stable (E := E) b prime) (Finset.empty_subset dyadic) (by simp)).1
  have hnorm_ne : Algebra.norm ℤ xZ ≠ 0 := by
    intro h0
    have h0' : (Algebra.norm ℤ xZ).natAbs = 0 := by rw [h0]; rfl
    exact (@Nat.card_pos _ ⟨0⟩ hfin_M).ne' (hnorm_nat.symm.trans h0')
  let _ : New.DVR ℤ_[2] := {}
  have hlen_theta :
      Module.length ℤ_[2] (A ⧸ Ideal.span {thetaA}) =
        ((Nat.card (M₀ ⧸ normImage conj M₀)).factorization 2 : ℕ∞) :=
    (length_quotient_span_eq_of_algEquiv eA heA_theta).trans <|
      (length_quotient_span_monoidAlgebra_padicInt xZ hnorm_ne).trans
        (congrArg (fun k ↦ (k.factorization 2 : ℕ∞)) hnorm_nat)
  have hlen_M :
      Module.length ℤ_[2] (A ⊗[ℤ[GalH]] M₀) =
        ((Nat.card (M₀ ⧸ normImage conj M₀)).factorization 2 : ℕ∞) :=
    (minusModuleCoefficientLinear ℤ_[2] conj M₀).length_eq.trans
      (@length_padicInt_tensor_finite 2 _ (M₀ ⧸ normImage conj M₀) _ hfin_M)
  exact ⟨by rw [hlen_theta]; exact WithTop.coe_ne_top, hlen_M.trans hlen_theta.symm⟩

/-- **Unconditional `E-RW` `B = ∅` dyadic `RibetIndexComparison` (ZERO `hS2` assumption —
nonvacuous on EVERY physical stage `P.E s`!):** -/
theorem dyadic_ribetIndexComparison_of_markedEmpty
    (prime : New.FinPlace realBase)
    {η : Ideal (𝓞 realBase) →* ℤ}
    (hη : New.OddPart.IsRelSymbol 2 E η)
    (hηq : η prime.asIdeal ≠ 0)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 realBase) ∈ prime.asIdeal →
      Module.finrank ℚ realBase + 1 < r)
    (θ_empty : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ)
    (hθ_eval :
      let U := layerPlusSubgroup 2 E b
      let c := layerPlusConj 2 E b
      let _ : Finite (Gal(New.Ω / realBase) ⧸ U.toSubgroup) :=
        U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
      let _ : Fintype (Gal(New.Ω / realBase) ⧸ U.toSubgroup) := Fintype.ofFinite _
      ∀ (ψ : (Gal(New.Ω / realBase) ⧸ U.toSubgroup) →* Multiplicative New.QZ), ψ c ≠ 1 →
        (∑ g : Gal(New.Ω / realBase) ⧸ U.toSubgroup,
          (New.qzToComplex (ψ g) : ℂ) * (θ_empty (layerPlusEmb 2 E b g) : ℂ)) =
        (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) prime.asIdeal * (prime.q : ℂ)) *
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)
    {n : ℕ} (A_mat : Matrix (Fin n) (Fin n) A)
    (hPres : Nonempty ((A ⊗[ℤ[GalH]] Nabla (markedEmpty(prime))) ≃ₗ[A]
      ((Fin n → A) ⧸ LinearMap.range (Matrix.toLin' A_mat)))) :
    ERH.DKRibet.RibetIndexComparison A_mat.det
      (algebraMap ℤ[GalH] A (inverseClassTheta (E := E) b θ_empty)) := by
  obtain ⟨ePres⟩ := hPres
  let : NeZero (2 ^ b) := ⟨pow_ne_zero b Nat.prime_two.ne_zero⟩
  let cyc := New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (2 ^ b)
  let _ : Fintype cyc.range := Fintype.ofFinite cyc.range
  let eA : A ≃ₐ[ℤ_[2]] MonoidAlgebra ℤ_[2] cyc.range :=
    minusGroupRingLayerEquivCyc (ℓ := 2) (E := E) ℤ_[2] b
  let _ : Module.Free ℤ_[2] A := Module.Free.of_equiv eA.toLinearEquiv.symm
  let _ : Module.Finite ℤ_[2] A := Module.Finite.equiv eA.toLinearEquiv.symm
  have hlen := dyadic_length_markedEmpty_eq_theta (E := E) b prime hη hηq hchar θ_empty hθ_eval
  let _ : New.DVR ℤ_[2] := {}
  have hdet_len :
      Module.length ℤ_[2] (A ⧸ Ideal.span {A_mat.det}) =
        Module.length ℤ_[2] (A ⊗[ℤ[GalH]] Nabla (markedEmpty(prime))) := by
    have h1 := New.length_quotient_range_toLin'_eq_length_quotient_span_det (O := ℤ_[2]) A_mat
    exact h1.symm.trans (ePres.restrictScalars ℤ_[2]).length_eq.symm
  exact ERH.DKRibet.RibetIndexComparison.integralLength (O := ℤ_[2]) hlen.1
    (hdet_len.trans hlen.2)

/-- **Presentation-free "inclusion implies equality" on `E-RW`'s canonical `B = ∅` `markedFiniteSquare`
(ZERO `hS2` assumption — nonvacuous on EVERY physical stage `P.E s`!):**
combining `dyadic_length_markedEmpty_eq_theta` with `New.Selmer.fitt_eq_span_of_le_of_length_eq`
(`FittingIdealInclusionEquality.lean`): if `A ⊗[ℤ[GalH]] Nabla (markedEmpty(prime))` has a square
presentation `(φ, A_mat)` and `fitt A ≤ Ideal.span {thetaA}`, then `fitt A = Ideal.span {thetaA}`! -/
theorem dyadic_fitt_markedEmpty_eq_span_of_le
    (prime : New.FinPlace realBase)
    {η : Ideal (𝓞 realBase) →* ℤ}
    (hη : New.OddPart.IsRelSymbol 2 E η)
    (hηq : η prime.asIdeal ≠ 0)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 realBase) ∈ prime.asIdeal →
      Module.finrank ℚ realBase + 1 < r)
    (θ_empty : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ)
    (hθ_eval :
      let U := layerPlusSubgroup 2 E b
      let c := layerPlusConj 2 E b
      let _ : Finite (Gal(New.Ω / realBase) ⧸ U.toSubgroup) :=
        U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
      let _ : Fintype (Gal(New.Ω / realBase) ⧸ U.toSubgroup) := Fintype.ofFinite _
      ∀ (ψ : (Gal(New.Ω / realBase) ⧸ U.toSubgroup) →* Multiplicative New.QZ), ψ c ≠ 1 →
        (∑ g : Gal(New.Ω / realBase) ⧸ U.toSubgroup,
          (New.qzToComplex (ψ g) : ℂ) * (θ_empty (layerPlusEmb 2 E b g) : ℂ)) =
        (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) prime.asIdeal * (prime.q : ℂ)) *
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)
    {n : ℕ} (φ : Fin n → A ⊗[ℤ[GalH]] Nabla (markedEmpty(prime)))
    (hφ : Submodule.span A (Set.range φ) = ⊤)
    (A_mat : Matrix (Fin n) (Fin n) A)
    (hA : New.Selmer.relations A φ = Submodule.span A (Set.range fun i : Fin n ↦ A_mat i))
    [Module.Finite A (A ⊗[ℤ[GalH]] Nabla (markedEmpty(prime)))]
    (hle : New.Selmer.fitt A (A ⊗[ℤ[GalH]] Nabla (markedEmpty(prime))) ≤
      Ideal.span {algebraMap ℤ[GalH] A (inverseClassTheta (E := E) b θ_empty)}) :
    New.Selmer.fitt A (A ⊗[ℤ[GalH]] Nabla (markedEmpty(prime))) =
      Ideal.span {algebraMap ℤ[GalH] A (inverseClassTheta (E := E) b θ_empty)} := by
  let : NeZero (2 ^ b) := ⟨pow_ne_zero b Nat.prime_two.ne_zero⟩
  let cyc := New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (2 ^ b)
  let _ : Fintype cyc.range := Fintype.ofFinite cyc.range
  let eA : A ≃ₐ[ℤ_[2]] MonoidAlgebra ℤ_[2] cyc.range :=
    minusGroupRingLayerEquivCyc (ℓ := 2) (E := E) ℤ_[2] b
  let _ : Module.Free ℤ_[2] A := Module.Free.of_equiv eA.toLinearEquiv.symm
  let _ : Module.Finite ℤ_[2] A := Module.Finite.equiv eA.toLinearEquiv.symm
  have hlen := dyadic_length_markedEmpty_eq_theta (E := E) b prime hη hηq hchar θ_empty hθ_eval
  let _ : New.DVR ℤ_[2] := {}
  exact New.Selmer.fitt_eq_span_of_le_of_length_eq (O := ℤ_[2]) φ hφ A_mat hA
    (algebraMap ℤ[GalH] A (inverseClassTheta (E := E) b θ_empty)) hle hlen.1 hlen.2

end DyadicMarkedEmptyCaller

end MarkedEmptyDyadicFitting

/-! ## Part 5B: Exact `ℓ = 2` Nonvanishing-Locus `orbitCharGroupRing ℤ_[2]` Smoothing-Index Comparison -/

section DyadicOrbitCharGroupRingIndex

open NumberField New.Selmer New.OddPart.RitterWeiss New.OddPart.RitterWeiss.Tate
open scoped MonoidAlgebra TensorProduct DiscreteCoefficients

private local instance instDOCThePrime2 : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩

private local instance instDOCBaseAlgebra (b : ℕ) {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω] :
    Algebra (maximalRealSubfield E) (New.OddPart.layerField 2 E b) :=
  layerBaseAlgebra b

private local instance instDOCIsGalois (b : ℕ) {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω] :
    IsGalois (maximalRealSubfield E) (New.OddPart.layerField 2 E b) :=
  isGalois_layer_over_real (ℓ := 2) (E := E) b

private local instance instDOCCommGroup (b : ℕ) {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω] :
    CommGroup (New.OddPart.layerField 2 E b ≃ₐ[maximalRealSubfield E] New.OddPart.layerField 2 E b) :=
  layerAutCommGroup 2 E b

private local instance instDOCMinusAlg (b : ℕ) {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω] :
    Algebra ℤ[New.OddPart.layerField 2 E b ≃ₐ[maximalRealSubfield E] New.OddPart.layerField 2 E b]
      (minusGroupRing ℤ_[2]
        (New.OddPart.layerField 2 E b ≃ₐ[maximalRealSubfield E] New.OddPart.layerField 2 E b)
        (layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true)) :=
  minusScalarAlgebra ℤ_[2] (layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true)

private abbrev docUpper {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :=
  let w := markedFinitePlace (F := F) A base h j
  (Rep.ind (MulAction.stabilizer (K ≃ₐ[F] K) w).subtype
    (Rep.of (action (localFundamentalCocycle F w)))).ρ.asModule

private abbrev docLower {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :=
  let w := markedFinitePlace (F := F) A base h j
  (Rep.ind (MulAction.stabilizer (K ≃ₐ[F] K) w).subtype
    (Rep.of (Representation.leftRegular ℤ (MulAction.stabilizer (K ≃ₐ[F] K) w)))).ρ.asModule

private local instance instDOCUpperAdd {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :
    AddCommGroup (docUpper (F := F) A base h j) := inferInstance

private local instance instDOCUpperModule {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :
    Module ℤ[K ≃ₐ[F] K] (docUpper (F := F) A base h j) := inferInstance

private local instance instDOCLowerAdd {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :
    AddCommGroup (docLower (F := F) A base h j) := inferInstance

private local instance instDOCLowerModule {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {B D : Finset (New.FinPlace K)}
    (A : Finset (InfinitePlace K)) (base : D ⊕ (Finset.univ : Finset (InfinitePlace K)))
    (h : B ⊆ D) (j : exceptionalOrbits (F := F) B A) :
    Module ℤ[K ≃ₐ[F] K] (docLower (F := F) A base h j) := inferInstance

/-- **Quotient cardinality by a non-zerodivisor via `Algebra.norm ℤ_[ℓ]` (all primes `ℓ`, incl. `ℓ = 2`):**
for any finite free integral `ℤ_[ℓ]`-domain `O` and `x : O` with `Algebra.norm ℤ_[ℓ] x ≠ 0`,
`Nat.card (O ⧸ Ideal.span {x}) = ℓ ^ (IsDiscreteValuationRing.addVal ℤ_[ℓ] (Algebra.norm ℤ_[ℓ] x)).toNat`. -/
theorem card_quotient_span_eq_pow_addVal_norm_padicInt {ℓ : ℕ} [New.ThePrime ℓ]
    {O : Type} [CommRing O] [IsDomain O] [Algebra ℤ_[ℓ] O]
    [Module.Finite ℤ_[ℓ] O] [Module.Free ℤ_[ℓ] O]
    (x : O) (hx : Algebra.norm ℤ_[ℓ] x ≠ 0) :
    Nat.card (O ⧸ Ideal.span {x}) =
      ℓ ^ (IsDiscreteValuationRing.addVal ℤ_[ℓ] (Algebra.norm ℤ_[ℓ] x)).toNat := by
  let _ : New.DVR ℤ_[ℓ] := {}
  have hlen : Module.length ℤ_[ℓ] (O ⧸ Ideal.span {x}) =
      IsDiscreteValuationRing.addVal ℤ_[ℓ] (Algebra.norm ℤ_[ℓ] x) :=
    New.length_quotient_span_singleton_eq_addVal_norm (O := ℤ_[ℓ]) x
  have hval_ne : IsDiscreteValuationRing.addVal ℤ_[ℓ] (Algebra.norm ℤ_[ℓ] x) ≠ ⊤ :=
    (IsDiscreteValuationRing.addVal_eq_top_iff (R := ℤ_[ℓ])).not.2 hx
  have hlt : Module.length ℤ_[ℓ] (O ⧸ Ideal.span {x}) < ⊤ := by
    rw [hlen]; exact lt_top_iff_ne_top.2 hval_ne
  have hres_card : Nat.card (IsLocalRing.ResidueField ℤ_[ℓ]) = ℓ := by
    have hmax : IsLocalRing.maximalIdeal ℤ_[ℓ] = Ideal.span {(ℓ : ℤ_[ℓ])} :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer (ℓ : ℤ_[ℓ])).1 PadicInt.irreducible_p
    have hker : RingHom.ker (PadicInt.toZModPow 1 : ℤ_[ℓ] →+* ZMod (ℓ ^ 1)) =
        IsLocalRing.maximalIdeal ℤ_[ℓ] := by
      rw [PadicInt.ker_toZModPow 1, pow_one, hmax]
    have hsurj : Function.Surjective (PadicInt.toZModPow 1 : ℤ_[ℓ] →+* ZMod (ℓ ^ 1)) :=
      ZMod.ringHom_surjective _
    let eRes : IsLocalRing.ResidueField ℤ_[ℓ] ≃+* ZMod (ℓ ^ 1) :=
      (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    rw [Nat.card_congr eRes.toEquiv, Nat.card_eq_fintype_card, ZMod.card, pow_one]
  rw [New.card_eq_pow_length (R := ℤ_[ℓ]) (X := O ⧸ Ideal.span {x}) hlt, hres_card]
  congr 1
  cases hv : IsDiscreteValuationRing.addVal ℤ_[ℓ] (Algebra.norm ℤ_[ℓ] x) with
  | top => exact absurd hv hval_ne
  | coe n =>
    simp [hlen, hv]

private lemma doc_finPlace_below_smul_eq
    {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (g : K ≃ₐ[F] K) (w : New.FinPlace K) :
    (g • w).below F = w.below F := by
  have hcomap : GroundTheory.Global.AdeleBaseChange.comapPrime g.toRingEquiv (g • w) = w := by
    rw [GroundTheory.Global.AdeleBaseChange.comapPrime_eq_inv_smul, inv_smul_smul]
  conv_rhs => rw [← hcomap]
  apply IsDedekindDomain.HeightOneSpectrum.ext; ext x
  change algebraMap (𝓞 F) (𝓞 K) x ∈ (g • w).asIdeal ↔
    RingOfIntegers.mapRingHom (g : K →+* K) (algebraMap (𝓞 F) (𝓞 K) x) ∈ (g • w).asIdeal
  have hfix : RingOfIntegers.mapRingHom (g : K →+* K) (algebraMap (𝓞 F) (𝓞 K) x) =
      algebraMap (𝓞 F) (𝓞 K) x :=
    RingOfIntegers.coe_injective (g.commutes (x : F))
  rw [hfix]

/-- The canonical `B = ∅` `E-RW` `markedFiniteSquare` minus-cone cardinality on the abelian CM
subfield `H_K = abelianQuotSubfield (layerPlusSubgroup 2 E b) K` (`c ∉ K`), smoothed at `prime`.
Equals `1` when `c ∈ K` (unused branch). -/
noncomputable def dyadicSubfieldConeCard
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (b : ℕ) (prime : New.FinPlace (maximalRealSubfield E))
    (K : Subgroup (Gal(New.Ω / maximalRealSubfield E) ⧸ (layerPlusSubgroup 2 E b).toSubgroup)) : ℕ :=
  if hcK : layerPlusConj 2 E b ∉ K then
    let base := maximalRealSubfield E
    let U := layerPlusSubgroup 2 E b
    let HK := New.abelianQuotSubfield U K
    let _ : @IsScalarTower base (New.OddPart.layerField 2 E b) New.Ω
        Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let _ : @IsScalarTower base (maximalRealSubfield (New.OddPart.layerField 2 E b))
        (New.OddPart.layerField 2 E b) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let _ : NumberField HK := New.numberField_abelianQuotSubfield (H := New.OddPart.layerField 2 E b) U K
    let _ : IsCMField HK := New.isCMField_abelianQuotSubfield (H := New.OddPart.layerField 2 E b)
      U (layerPlusConj 2 E b) (layerPlusMaxRealSubgroup 2 E b) rfl K (layerPlusConj_ne_one b) hcK
    let allArch : Finset (InfinitePlace HK) := Finset.univ
    let w₀ : InfinitePlace HK := Classical.choice inferInstance
    let basePt : (∅ : Finset (New.FinPlace HK)) ⊕ allArch := Sum.inr ⟨w₀, Finset.mem_univ w₀⟩
    let T_K : Set (New.FinPlace HK) := {w : New.FinPlace HK | w.below base = prime}
    let M := Nabla (markedFiniteSquare (F := base) (B := ∅) (D := ∅) allArch basePt T_K
      (fun _ _ hv ↦ (Finset.notMem_empty _ hv).elim) (fun _ _ _ ↦ Finset.mem_univ _)
      (fun g w hw ↦ (doc_finPlace_below_smul_eq g w).trans hw) (Finset.Subset.refl ∅))
    Nat.card (M ⧸ normImage (cmConjugation base HK) M)
  else 1

theorem dyadicSubfieldConeCard_eq_norm_prod
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (b : ℕ) (prime : New.FinPlace (maximalRealSubfield E))
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : New.OddPart.IsRelSymbol 2 E η)
    (hηq : η prime.asIdeal ≠ 0)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ prime.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)
    (K : Subgroup (Gal(New.Ω / maximalRealSubfield E) ⧸ (layerPlusSubgroup 2 E b).toSubgroup))
    (hcK : layerPlusConj 2 E b ∉ K) :
    let U := layerPlusSubgroup 2 E b
    let U_K := New.abelianSubgroup U K
    let _ : Finite (Gal(New.Ω / maximalRealSubfield E) ⧸ U_K.toSubgroup) :=
      U_K.toSubgroup.quotient_finite_of_isOpen U_K.isOpen'
    let _ : Fintype ((Gal(New.Ω / maximalRealSubfield E) ⧸ U_K.toSubgroup) →* Multiplicative New.QZ) :=
      Fintype.ofFinite _
    ‖∏ ψK ∈ Finset.univ.filter (fun ψK : (Gal(New.Ω / maximalRealSubfield E) ⧸ U_K.toSubgroup) →*
          Multiplicative New.QZ ↦ ψK (New.abelianSubgroupConj U (layerPlusConj 2 E b) K) ≠ 1),
        ((1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U_K ψK) prime.asIdeal * (prime.q : ℂ)) *
          New.QZChar.artinHeckeL (New.pullbackQZChar U_K ψK) 0)‖ =
      (dyadicSubfieldConeCard b prime K : ℝ) := by
  intro U U_K _ _
  rw [← New.prod_odd_ker_ge_eq_prod_odd_subfield U (layerPlusConj 2 E b) K
    (fun χ ↦ (1 - New.QZChar.artinHeckeChar χ prime.asIdeal * (prime.q : ℂ)) *
      New.QZChar.artinHeckeL χ 0)]
  unfold dyadicSubfieldConeCard
  rw [dite_eq_left hcK]
  exact norm_prod_odd_smoothed_empty_L_zero_eq_card_subfield_markedFiniteSquare b prime hη hηq hchar
    K hcK _

theorem dyadicSubfieldConeCard_pos
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (b : ℕ) (prime : New.FinPlace (maximalRealSubfield E))
    (K : Subgroup (Gal(New.Ω / maximalRealSubfield E) ⧸ (layerPlusSubgroup 2 E b).toSubgroup)) :
    0 < dyadicSubfieldConeCard b prime K := by
  by_cases hcK : layerPlusConj 2 E b ∉ K
  · unfold dyadicSubfieldConeCard
    rw [dite_eq_left hcK]
    let base := maximalRealSubfield E
    let U := layerPlusSubgroup 2 E b
    let HK := New.abelianQuotSubfield U K
    let _ : @IsScalarTower base (New.OddPart.layerField 2 E b) New.Ω
        Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let _ : @IsScalarTower base (maximalRealSubfield (New.OddPart.layerField 2 E b))
        (New.OddPart.layerField 2 E b) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let _ : NumberField HK := New.numberField_abelianQuotSubfield (H := New.OddPart.layerField 2 E b) U K
    let _ : IsCMField HK := New.isCMField_abelianQuotSubfield (H := New.OddPart.layerField 2 E b)
      U (layerPlusConj 2 E b) (layerPlusMaxRealSubgroup 2 E b) rfl K (layerPlusConj_ne_one b) hcK
    let allArch : Finset (InfinitePlace HK) := Finset.univ
    let w₀ : InfinitePlace HK := Classical.choice inferInstance
    let basePt : (∅ : Finset (New.FinPlace HK)) ⊕ allArch := Sum.inr ⟨w₀, Finset.mem_univ w₀⟩
    let T_K : Set (New.FinPlace HK) := {w : New.FinPlace HK | w.below base = prime}
    have hT_K_fin : T_K.Finite := by
      have hpre : T_K = FinPlace.comap (algebraMap base HK) ⁻¹' ({prime} : Set (New.FinPlace base)) := rfl
      rw [hpre]
      simpa [Set.preimage_compl] using
        New.tendsto_place_comap_cofinite (algebraMap base HK)
          (Set.finite_singleton prime).compl_mem_cofinite
    have := (markedFiniteSquare_minus_finite_and_card_eq (F := base) (K := HK) (B := ∅) (D := ∅)
      basePt T_K hT_K_fin (fun _ _ hv ↦ (Finset.notMem_empty _ hv).elim)
      (fun _ hv ↦ (Finset.notMem_empty _ hv).elim)
      (fun g w hw ↦ (doc_finPlace_below_smul_eq g w).trans hw) (Finset.Subset.refl ∅) (by simp)).1
    exact Nat.card_pos
  · unfold dyadicSubfieldConeCard
    rw [dite_eq_right hcK]
    exact Nat.one_pos

/-- **Exact `ℝ` nonvanishing-locus dyadic smoothing-index comparison on `E-RW`'s `B = ∅` subfield
`markedFiniteSquare` cones (ZERO `hS2` assumption, ZERO `IsCyclic` assumption — valid on EVERY
physical stage `P.E s` and EVERY depth `b : ℕ`!):**
for literal `OddClasses.classCoeff 2 η b` `θ`:
`‖∏_{ψ ∈ Ω₂} ∑ g, qzToComplex (ψ g) * θ g‖ * E_odd * ∏_{I odd} coneCard(H_I) = E_even * ∏_{I even} coneCard(H_I)`. -/
theorem norm_prod_nonvanishing_dyadic_theta_mul_odd_eq_even
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω] [New.HasUnitSubStar E]
    (b : ℕ) (prime : New.FinPlace (maximalRealSubfield E))
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : New.OddPart.IsRelSymbol 2 E η)
    {q₀ : (ZMod (2 ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (2 ^ b))ˣ) : ZMod (2 ^ b)) = (prime.q : ZMod (2 ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η prime.asIdeal)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ prime.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)
    {z_val : (ZMod (2 ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ t, New.IsDirichletValue (New.OddPart.classCoeff 2 η b t) 0 (z_val t))
    {θ : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ t, (θ t : ℂ) = z_val t - (prime.q : ℂ) * z_val (t * q₀⁻¹)) :
    let U := layerPlusSubgroup 2 E b
    let c := layerPlusConj 2 E b
    let H := New.OddPart.layerField 2 E b
    let _ : @IsScalarTower (maximalRealSubfield E) H New.Ω
        Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let _ : @IsScalarTower (maximalRealSubfield E) (maximalRealSubfield H) H
        Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let S₂ : Finset (New.FinPlace (maximalRealSubfield E)) :=
      (New.placesDividing (maximalRealSubfield E) 2).toFinite.toFinset
    let _ : Finite (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) :=
      U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) := Fintype.ofFinite _
    let _ : Fintype ((Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →* Multiplicative New.QZ) :=
      Fintype.ofFinite _
    let E_odd : ℕ := ∏ v ∈ S₂, ∏ I ∈ (S₂.erase v).powerset.filter
      (fun I ↦ Odd I.card ∧ c ∉ New.decompSubgroupFinset U I),
      New.abelianQuotDepletionFactor (H := H) U (layerPlusConj_mul_self b) (layerPlusConj_ne_one b)
        (layerPlusMaxRealSubgroup 2 E b) rfl (New.decompSubgroupFinset U I) v
    let E_even : ℕ := ∏ v ∈ S₂, ∏ I ∈ (S₂.erase v).powerset.filter
      (fun I ↦ Even I.card ∧ c ∉ New.decompSubgroupFinset U I),
      New.abelianQuotDepletionFactor (H := H) U (layerPlusConj_mul_self b) (layerPlusConj_ne_one b)
        (layerPlusMaxRealSubgroup 2 E b) rfl (New.decompSubgroupFinset U I) v
    ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →*
          Multiplicative New.QZ ↦ ψ c ≠ 1 ∧
            (∑ g : Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup,
              (New.qzToComplex (ψ g) : ℂ) * (θ (layerPlusEmb 2 E b g) : ℂ)) ≠ 0),
        ∑ g : Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup,
          (New.qzToComplex (ψ g) : ℂ) * (θ (layerPlusEmb 2 E b g) : ℂ)‖ *
      (E_odd : ℝ) *
      (∏ I ∈ S₂.powerset.filter (fun I ↦ Odd I.card ∧ c ∉ New.decompSubgroupFinset U I),
        (dyadicSubfieldConeCard b prime (New.decompSubgroupFinset U I) : ℝ)) =
    (E_even : ℝ) *
      (∏ I ∈ S₂.powerset.filter (fun I ↦ Even I.card ∧ c ∉ New.decompSubgroupFinset U I),
        (dyadicSubfieldConeCard b prime (New.decompSubgroupFinset U I) : ℝ)) := by
  intro U c H hSTΩ hSTmr S₂ hFinG hFintypeG hFintypeHom E_odd E_even
  have hηq : η prime.asIdeal ≠ 0 := by rw [← hq₂]; exact Units.ne_zero q₀.2
  have hS₂ : ∀ v : New.FinPlace (maximalRealSubfield E), v ∈ S₂ ↔ η v.asIdeal = 0 := fun v ↦ by
    rw [Set.Finite.mem_toFinset, New.OddPart.isRelSymbol_eq_zero_iff_dvd_prime_of_hasUnitSubStar hη v]
    rfl
  have hmain := prod_nonvanishing_sum_theta_mul_eq hη b S₂ hS₂ hq₁ hq₂ hz hθ
  dsimp only at hmain
  have hodd_eq :
      (∏ I ∈ S₂.powerset.filter (fun I ↦ Odd I.card ∧ c ∉ New.decompSubgroupFinset U I),
        let U_I := New.abelianSubgroup U (New.decompSubgroupFinset U I)
        let _ : Finite (Gal(New.Ω / maximalRealSubfield E) ⧸ U_I.toSubgroup) :=
          U_I.toSubgroup.quotient_finite_of_isOpen U_I.isOpen'
        let _ : Fintype ((Gal(New.Ω / maximalRealSubfield E) ⧸ U_I.toSubgroup) →*
              Multiplicative New.QZ) := Fintype.ofFinite _
        ‖∏ ψI ∈ Finset.univ.filter (fun ψI : (Gal(New.Ω / maximalRealSubfield E) ⧸ U_I.toSubgroup) →*
              Multiplicative New.QZ ↦
            ψI (New.abelianSubgroupConj U c (New.decompSubgroupFinset U I)) ≠ 1),
          ((1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U_I ψI) prime.asIdeal * (prime.q : ℂ)) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U_I ψI) 0)‖) =
      ∏ I ∈ S₂.powerset.filter (fun I ↦ Odd I.card ∧ c ∉ New.decompSubgroupFinset U I),
        (dyadicSubfieldConeCard b prime (New.decompSubgroupFinset U I) : ℝ) :=
    Finset.prod_congr rfl fun I hI ↦
      dyadicSubfieldConeCard_eq_norm_prod b prime hη hηq hchar (New.decompSubgroupFinset U I)
        (Finset.mem_filter.1 hI).2.2
  have heven_eq :
      (∏ I ∈ S₂.powerset.filter (fun I ↦ Even I.card ∧ c ∉ New.decompSubgroupFinset U I),
        let U_I := New.abelianSubgroup U (New.decompSubgroupFinset U I)
        let _ : Finite (Gal(New.Ω / maximalRealSubfield E) ⧸ U_I.toSubgroup) :=
          U_I.toSubgroup.quotient_finite_of_isOpen U_I.isOpen'
        let _ : Fintype ((Gal(New.Ω / maximalRealSubfield E) ⧸ U_I.toSubgroup) →*
              Multiplicative New.QZ) := Fintype.ofFinite _
        ‖∏ ψI ∈ Finset.univ.filter (fun ψI : (Gal(New.Ω / maximalRealSubfield E) ⧸ U_I.toSubgroup) →*
              Multiplicative New.QZ ↦
            ψI (New.abelianSubgroupConj U c (New.decompSubgroupFinset U I)) ≠ 1),
          ((1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U_I ψI) prime.asIdeal * (prime.q : ℂ)) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U_I ψI) 0)‖) =
      ∏ I ∈ S₂.powerset.filter (fun I ↦ Even I.card ∧ c ∉ New.decompSubgroupFinset U I),
        (dyadicSubfieldConeCard b prime (New.decompSubgroupFinset U I) : ℝ) :=
    Finset.prod_congr rfl fun I hI ↦
      dyadicSubfieldConeCard_eq_norm_prod b prime hη hηq hchar (New.decompSubgroupFinset U I)
        (Finset.mem_filter.1 hI).2.2
  rw [hodd_eq, heven_eq] at hmain
  exact hmain

/-- **Exact `2`-primary alternating `E-RW` subfield cone-order identity on `orbitCharGroupRing ℤ_[2]`
for literal `OddClasses.classCoeff 2 η b` `inverseClassTheta b θ` (ZERO `hS2` assumption,
ZERO `IsCyclic` assumption — valid on EVERY physical stage `P.E s` and EVERY depth `b : ℕ`!):**
for any finite family of integral `ℤ_[2]`-domains `O_ : ι → Type` and odd characters
`χ : ∀ i, G →* (O_ i)ˣ` defining a finite-index character order `R_nz := orbitCharGroupRing ℤ_[2] G O_ χ`
whose norm product `∏ i, Algebra.norm ℤ_[2] (θ_nz.1 i)` equals a rational integer `r : ℤ` matching the
complex norm of `∏_{ψ ∈ Ω₂} ∑ g, qzToComplex (ψ g) * θ g`:
`Nat.card (R_nz ⧸ Ideal.span {θ_nz}) * 2 ^ E_odd.factorization 2 * ∏_{I odd} 2 ^ (coneCard I).factorization 2 =`
`  2 ^ E_even.factorization 2 * ∏_{I even} 2 ^ (coneCard I).factorization 2`! -/
theorem card_orbitCharGroupRing_quotient_inverseClassTheta_mul_odd_eq_even
    {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω] [New.HasUnitSubStar E]
    (b : ℕ) (prime : New.FinPlace (maximalRealSubfield E))
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : New.OddPart.IsRelSymbol 2 E η)
    {q₀ : (ZMod (2 ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (2 ^ b))ˣ) : ZMod (2 ^ b)) = (prime.q : ZMod (2 ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η prime.asIdeal)
    (hchar : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ prime.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)
    {z_val : (ZMod (2 ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ t, New.IsDirichletValue (New.OddPart.classCoeff 2 η b t) 0 (z_val t))
    {θ : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ t, (θ t : ℂ) = z_val t - (prime.q : ℂ) * z_val (t * q₀⁻¹))
    {ι : Type} [Fintype ι] (O_ : ι → Type)
    [∀ i, CommRing (O_ i)] [∀ i, IsDomain (O_ i)] [∀ i, Algebra ℤ_[2] (O_ i)]
    [∀ i, Module.Finite ℤ_[2] (O_ i)] [∀ i, Module.Free ℤ_[2] (O_ i)]
    (χ : ∀ i : ι, (New.OddPart.layerField 2 E b ≃ₐ[maximalRealSubfield E] New.OddPart.layerField 2 E b) →*
      (O_ i)ˣ)
    (hodd : ∀ i : ι, (χ i (layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true) : O_ i) = -1)
    (hfin : (orbitCharGroupRing ℤ_[2]
        (New.OddPart.layerField 2 E b ≃ₐ[maximalRealSubfield E] New.OddPart.layerField 2 E b) O_ χ).toSubring.toAddSubgroup.index ≠ 0) :
    let base := maximalRealSubfield E
    let H := New.OddPart.layerField 2 E b
    let G := H ≃ₐ[base] H
    let cAut : G := layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
    let A := minusGroupRing ℤ_[2] G cAut
    let R_nz := orbitCharGroupRing ℤ_[2] G O_ χ
    let θ_nz : R_nz := minusOrbitCharEvalToRing ℤ_[2] G O_ χ hodd
      (algebraMap ℤ[G] A (inverseClassTheta (E := E) b θ))
    let U := layerPlusSubgroup 2 E b
    let c := layerPlusConj 2 E b
    let _ : @IsScalarTower base H New.Ω
        Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let _ : @IsScalarTower base (maximalRealSubfield H) H
        Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let S₂ : Finset (New.FinPlace base) := (New.placesDividing base 2).toFinite.toFinset
    let _ : Finite (Gal(New.Ω / base) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype (Gal(New.Ω / base) ⧸ U.toSubgroup) := Fintype.ofFinite _
    let _ : Fintype ((Gal(New.Ω / base) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
    let E_odd : ℕ := ∏ v ∈ S₂, ∏ I ∈ (S₂.erase v).powerset.filter
      (fun I ↦ Odd I.card ∧ c ∉ New.decompSubgroupFinset U I),
      New.abelianQuotDepletionFactor (H := H) U (layerPlusConj_mul_self b) (layerPlusConj_ne_one b)
        (layerPlusMaxRealSubgroup 2 E b) rfl (New.decompSubgroupFinset U I) v
    let E_even : ℕ := ∏ v ∈ S₂, ∏ I ∈ (S₂.erase v).powerset.filter
      (fun I ↦ Even I.card ∧ c ∉ New.decompSubgroupFinset U I),
      New.abelianQuotDepletionFactor (H := H) U (layerPlusConj_mul_self b) (layerPlusConj_ne_one b)
        (layerPlusMaxRealSubgroup 2 E b) rfl (New.decompSubgroupFinset U I) v
    ∀ (r_num r_den : ℤ), r_den ≠ 0 →
      (∏ i : ι, Algebra.norm ℤ_[2] (θ_nz.1 i)) * (r_den : ℤ_[2]) = (r_num : ℤ_[2]) →
      ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →*
            Multiplicative New.QZ ↦ ψ c ≠ 1 ∧
              (∑ g : Gal(New.Ω / base) ⧸ U.toSubgroup,
                (New.qzToComplex (ψ g) : ℂ) * (θ (layerPlusEmb 2 E b g) : ℂ)) ≠ 0),
          ∑ g : Gal(New.Ω / base) ⧸ U.toSubgroup,
            (New.qzToComplex (ψ g) : ℂ) * (θ (layerPlusEmb 2 E b g) : ℂ)‖ * (r_den.natAbs : ℝ) =
        (r_num.natAbs : ℝ) →
      Nat.card (R_nz ⧸ Ideal.span {θ_nz}) * 2 ^ E_odd.factorization 2 *
          (∏ I ∈ S₂.powerset.filter (fun I ↦ Odd I.card ∧ c ∉ New.decompSubgroupFinset U I),
            2 ^ (dyadicSubfieldConeCard b prime (New.decompSubgroupFinset U I)).factorization 2) =
        2 ^ E_even.factorization 2 *
          (∏ I ∈ S₂.powerset.filter (fun I ↦ Even I.card ∧ c ∉ New.decompSubgroupFinset U I),
            2 ^ (dyadicSubfieldConeCard b prime (New.decompSubgroupFinset U I)).factorization 2) := by
  intro base H G cAut A R_nz θ_nz U c hSTΩ hSTmr S₂ hFinG hFintypeG hFintypeHom E_odd E_even
    r_num r_den hr_den hnorm_padic hnorm_real
  have hana := norm_prod_nonvanishing_dyadic_theta_mul_odd_eq_even b prime hη hq₁ hq₂ hchar hz hθ
  dsimp only at hana
  -- Positivity of `E_odd`, `E_even`, and all subfield cone cardinalities.
  have hE_odd_pos : 0 < E_odd :=
    Finset.prod_pos fun v _ ↦ Finset.prod_pos fun I _ ↦
      New.abelianQuotDepletionFactor_pos (H := H) U (layerPlusConj_mul_self b) (layerPlusConj_ne_one b)
        (layerPlusMaxRealSubgroup 2 E b) rfl _ v
  have hE_even_pos : 0 < E_even :=
    Finset.prod_pos fun v _ ↦ Finset.prod_pos fun I _ ↦
      New.abelianQuotDepletionFactor_pos (H := H) U (layerPlusConj_mul_self b) (layerPlusConj_ne_one b)
        (layerPlusMaxRealSubgroup 2 E b) rfl _ v
  have hcone_odd_pos :
      0 < ∏ I ∈ S₂.powerset.filter (fun I ↦ Odd I.card ∧ c ∉ New.decompSubgroupFinset U I),
        dyadicSubfieldConeCard b prime (New.decompSubgroupFinset U I) :=
    Finset.prod_pos fun I _ ↦ dyadicSubfieldConeCard_pos b prime _
  have hcone_even_pos :
      0 < ∏ I ∈ S₂.powerset.filter (fun I ↦ Even I.card ∧ c ∉ New.decompSubgroupFinset U I),
        dyadicSubfieldConeCard b prime (New.decompSubgroupFinset U I) :=
    Finset.prod_pos fun I _ ↦ dyadicSubfieldConeCard_pos b prime _
  -- Exact natural-number equality from `hana` and `hnorm_real`.
  let P_odd : ℕ := ∏ I ∈ S₂.powerset.filter (fun I ↦ Odd I.card ∧ c ∉ New.decompSubgroupFinset U I),
    dyadicSubfieldConeCard b prime (New.decompSubgroupFinset U I)
  let P_even : ℕ := ∏ I ∈ S₂.powerset.filter (fun I ↦ Even I.card ∧ c ∉ New.decompSubgroupFinset U I),
    dyadicSubfieldConeCard b prime (New.decompSubgroupFinset U I)
  have hnat_R : ((r_num.natAbs * E_odd * P_odd : ℕ) : ℝ) = ((r_den.natAbs * E_even * P_even : ℕ) : ℝ) := by
    push_cast [P_odd, P_even]
    calc (r_num.natAbs : ℝ) * (E_odd : ℝ) *
            (∏ I ∈ S₂.powerset.filter (fun I ↦ Odd I.card ∧ c ∉ New.decompSubgroupFinset U I),
              (dyadicSubfieldConeCard b prime (New.decompSubgroupFinset U I) : ℝ))
        = (‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / base) ⧸ U.toSubgroup) →*
              Multiplicative New.QZ ↦ ψ c ≠ 1 ∧
                (∑ g : Gal(New.Ω / base) ⧸ U.toSubgroup,
                  (New.qzToComplex (ψ g) : ℂ) * (θ (layerPlusEmb 2 E b g) : ℂ)) ≠ 0),
            ∑ g : Gal(New.Ω / base) ⧸ U.toSubgroup,
              (New.qzToComplex (ψ g) : ℂ) * (θ (layerPlusEmb 2 E b g) : ℂ)‖ *
            (E_odd : ℝ) *
            (∏ I ∈ S₂.powerset.filter (fun I ↦ Odd I.card ∧ c ∉ New.decompSubgroupFinset U I),
              (dyadicSubfieldConeCard b prime (New.decompSubgroupFinset U I) : ℝ))) *
          (r_den.natAbs : ℝ) := by rw [← hnorm_real]; ring
      _ = ((E_even : ℝ) *
            (∏ I ∈ S₂.powerset.filter (fun I ↦ Even I.card ∧ c ∉ New.decompSubgroupFinset U I),
              (dyadicSubfieldConeCard b prime (New.decompSubgroupFinset U I) : ℝ))) *
          (r_den.natAbs : ℝ) := by rw [hana]
      _ = (r_den.natAbs : ℝ) * (E_even : ℝ) *
            (∏ I ∈ S₂.powerset.filter (fun I ↦ Even I.card ∧ c ∉ New.decompSubgroupFinset U I),
              (dyadicSubfieldConeCard b prime (New.decompSubgroupFinset U I) : ℝ)) := by ring
  have hnat : r_num.natAbs * E_odd * P_odd = r_den.natAbs * E_even * P_even := by
    exact_mod_cast hnat_R
  have hr_den_pos : 0 < r_den.natAbs := Int.natAbs_pos.2 hr_den
  have hr_num_ne : r_num ≠ 0 := by
    intro h0
    have h0' : r_num.natAbs = 0 := by rw [h0]; rfl
    rw [h0', zero_mul, zero_mul] at hnat
    exact (Nat.mul_pos (Nat.mul_pos hr_den_pos hE_even_pos) hcone_even_pos).ne hnat
  have hr_num_pos : 0 < r_num.natAbs := Int.natAbs_pos.2 hr_num_ne
  -- Each `Algebra.norm ℤ_[2] (θ_nz.1 i) ≠ 0`, hence `θ_nz.1 i ≠ 0`!
  have hprod_norm_ne : (∏ i : ι, Algebra.norm ℤ_[2] (θ_nz.1 i)) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hnorm_padic
    exact hr_num_ne (Int.cast_eq_zero.1 hnorm_padic.symm)
  have hnorm_i_ne (i : ι) : Algebra.norm ℤ_[2] (θ_nz.1 i) ≠ 0 := fun h0 ↦
    hprod_norm_ne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have hθ_nz_ne (i : ι) : θ_nz.1 i ≠ 0 := fun h0 ↦
    hnorm_i_ne i (by rw [h0, Algebra.norm_zero])
  -- Compute `Nat.card (R_nz ⧸ Ideal.span {θ_nz})` via `card_orbitCharGroupRing_quotient_span`!
  have hcard_R : Nat.card (R_nz ⧸ Ideal.span {θ_nz}) =
      ∏ i : ι, 2 ^ (IsDiscreteValuationRing.addVal ℤ_[2] (Algebra.norm ℤ_[2] (θ_nz.1 i))).toNat := by
    rw [card_orbitCharGroupRing_quotient_span ℤ_[2] G O_ χ θ_nz hθ_nz_ne hfin]
    exact Finset.prod_congr rfl fun i _ ↦
      card_quotient_span_eq_pow_addVal_norm_padicInt (θ_nz.1 i) (hnorm_i_ne i)
  -- Relate `∑ i, addVal (norm (θ_nz.1 i))` to `r_num.natAbs.factorization 2` and `r_den.natAbs.factorization 2`!
  have haddVal_prod :
      IsDiscreteValuationRing.addVal ℤ_[2] (∏ i : ι, Algebra.norm ℤ_[2] (θ_nz.1 i)) +
        IsDiscreteValuationRing.addVal ℤ_[2] (r_den : ℤ_[2]) =
      IsDiscreteValuationRing.addVal ℤ_[2] (r_num : ℤ_[2]) := by
    rw [← AddValuation.map_mul, hnorm_padic]
  have haddVal_sum :
      IsDiscreteValuationRing.addVal ℤ_[2] (∏ i : ι, Algebra.norm ℤ_[2] (θ_nz.1 i)) =
        ∑ i : ι, IsDiscreteValuationRing.addVal ℤ_[2] (Algebra.norm ℤ_[2] (θ_nz.1 i)) := by
    suffices ∀ s : Finset ι,
        IsDiscreteValuationRing.addVal ℤ_[2] (∏ i ∈ s, Algebra.norm ℤ_[2] (θ_nz.1 i)) =
          ∑ i ∈ s, IsDiscreteValuationRing.addVal ℤ_[2] (Algebra.norm ℤ_[2] (θ_nz.1 i)) from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp [AddValuation.map_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, AddValuation.map_mul, ih]
  have hsum_nat :
      (∑ i : ι, (IsDiscreteValuationRing.addVal ℤ_[2] (Algebra.norm ℤ_[2] (θ_nz.1 i))).toNat) +
        r_den.natAbs.factorization 2 = r_num.natAbs.factorization 2 := by
    rw [haddVal_sum, addVal_padicInt_intCast 2 hr_den, addVal_padicInt_intCast 2 hr_num_ne]
      at haddVal_prod
    have hcoe_sum :
        (∑ i : ι, IsDiscreteValuationRing.addVal ℤ_[2] (Algebra.norm ℤ_[2] (θ_nz.1 i))) =
          ((∑ i : ι, (IsDiscreteValuationRing.addVal ℤ_[2] (Algebra.norm ℤ_[2] (θ_nz.1 i))).toNat : ℕ) : ℕ∞) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne : IsDiscreteValuationRing.addVal ℤ_[2] (Algebra.norm ℤ_[2] (θ_nz.1 i)) ≠ ⊤ :=
        (IsDiscreteValuationRing.addVal_eq_top_iff (R := ℤ_[2])).not.2 (hnorm_i_ne i)
      exact (ENat.natCast_toNat hne).symm
    rw [hcoe_sum, ← Nat.cast_add] at haddVal_prod
    exact ENat.natCast_inj.1 haddVal_prod
  -- Compare `2`-adic factorizations of both sides of `hnat`!
  have hfac := congrArg (fun k : ℕ ↦ k.factorization 2) hnat
  rw [Nat.factorization_mul (Nat.mul_pos hr_num_pos hE_odd_pos).ne' hcone_odd_pos.ne',
    Nat.factorization_mul hr_num_pos.ne' hE_odd_pos.ne',
    Nat.factorization_mul (Nat.mul_pos hr_den_pos hE_even_pos).ne' hcone_even_pos.ne',
    Nat.factorization_mul hr_den_pos.ne' hE_even_pos.ne'] at hfac
  simp only [Finsupp.add_apply] at hfac
  have hP_odd_fac : P_odd.factorization 2 =
      ∑ I ∈ S₂.powerset.filter (fun I ↦ Odd I.card ∧ c ∉ New.decompSubgroupFinset U I),
        (dyadicSubfieldConeCard b prime (New.decompSubgroupFinset U I)).factorization 2 := by
    dsimp only [P_odd]
    rw [Nat.factorization_prod fun I _ ↦ (dyadicSubfieldConeCard_pos b prime _).ne']
    exact map_sum (Finsupp.applyAddHom 2) _ _
  have hP_even_fac : P_even.factorization 2 =
      ∑ I ∈ S₂.powerset.filter (fun I ↦ Even I.card ∧ c ∉ New.decompSubgroupFinset U I),
        (dyadicSubfieldConeCard b prime (New.decompSubgroupFinset U I)).factorization 2 := by
    dsimp only [P_even]
    rw [Nat.factorization_prod fun I _ ↦ (dyadicSubfieldConeCard_pos b prime _).ne']
    exact map_sum (Finsupp.applyAddHom 2) _ _
  rw [hP_odd_fac, hP_even_fac] at hfac
  rw [hcard_R, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    ← pow_add, ← pow_add, ← pow_add]
  congr 1
  omega

end DyadicOrbitCharGroupRingIndex

end New.BrumerStark
