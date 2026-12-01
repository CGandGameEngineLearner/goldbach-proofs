import New.Congruences.FirstOrder.CyclicLayerRibetIndex
import New.Congruences.BrumerStark.SelmerMinusAction
import New.Congruences.FirstOrder.LayerThetaArtinReading
import Lib.General.Algebra.GroupRingTransposeGenerators

/-!
# The action of `Gal(H_b/E⁺)` on the Selmer module of the layer, and its minus quotient

Let `H_b = E(μ_{p^b})` over `F = E⁺` and `D : LayerRibetDatum p E b`. The Selmer module
`Sel_Σ^{T}(H_b)` (`Σ` the primes over `p`, `T` the primes over `𝔮 = D.q`) carries the
contragredient action of the automorphisms of `H_b` that preserve `Σ` and `T`; the module
`D.selmer` of the odd Brumer–Stark statement is `ℤ_p ⊗ (Sel / (1 + c))` with `X` acting as the
chosen generator of `Gal(H_b/E)`. This file relates the two:

* `layerStab : Gal(H_b/E⁺) →* primeStab Σ T`: every automorphism over `E⁺` preserves `Σ` and
  `T`; `layerStab_layerAction`;
* `layerAction_eq_conj_mul_pow`: an element of `Gal(H_b/E⁺)` is a power of the generator times a
  power of complex conjugation;
* `mk_layerStab_smul`: on the minus quotient the element `x` acts as
  `sign(x) · (generator)^k`, where `k` is an exponent of the cyclotomic coordinate of `x`.

For `ERH.DasguptaKakdeOddInput` (fields `generators`, `dual_rows`, `local_relation` of
`RibetLayerPresentation`).
-/

noncomputable section

namespace New.OddPart.SelmerLayer

open New NumberField New.BrumerStark New.OddPart.RitterWeiss.Tate New.Selmer IsDedekindDomain
open scoped MonoidAlgebra
open Polynomial TensorProduct

variable {p b : ℕ} [ThePrime p] {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]

local notation "F" => maximalRealSubfield E
local notation "layer" => layerField p E b
local notation "G" => RibetLayerGroup p E b
local notation "cyc" => cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (p ^ b)

attribute [local instance] layerBaseAlgebra ribetLayerCommGroup

variable (p E b) in
/-- **Every automorphism of the layer over `E⁺` preserves the primes over `p` and the primes
over `𝔮`**: the homomorphism from `Gal(H_b/E⁺)` to the stabiliser acting on the Selmer
module. -/
def layerStab (𝔮 : FinPlace F) :
    G →* primeStab (placesDividing layer p) (layerPlacesAbove p E b 𝔮) where
  toFun x := ⟨x.toRingEquiv, by
    obtain ⟨g, ε, rfl⟩ := exists_layerAction b x
    exact (layerTwistAut b 𝔮 g ε).2⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

theorem layerStab_layerAction (𝔮 : FinPlace F) (g : Gal(Ω/E)) (ε : Bool) :
    layerStab p b E 𝔮 (layerAction b g ε) = layerTwistAut b 𝔮 g ε :=
  Subtype.ext rfl

variable (p E b) in
/-- The action of `Gal(H_b/E⁺)` on the Selmer module of the layer, through `layerStab`. -/
abbrev layerSelAction (𝔮 : FinPlace F) :
    DistribMulAction G (Sel layer (placesDividing layer p) (layerPlacesAbove p E b 𝔮)) :=
  DistribMulAction.compHom _ (layerStab p b E 𝔮)

attribute [local instance] layerSelAction

/-- The trivial twist is the identity of the layer. -/
theorem layerAction_one_false : layerAction (ℓ := p) (E := E) b (1 : Gal(Ω/E)) false = 1 := by
  apply (layerLabelEquiv (ℓ := p) (E := E) b).injective
  apply Subtype.ext
  rw [layerLabelEquiv_apply, map_one]
  exact layerClass_one

theorem layerAction_pow_false (g : Gal(Ω/E)) (k : ℕ) :
    layerAction (ℓ := p) b (g ^ k) false = layerAction b g false ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, layerAction_one_false]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact layerAction_mul b (g ^ k) g false false

namespace LayerRibetDatum

variable (D : LayerRibetDatum (p := p) (E := E) (b := b))

/-- **An element of `Gal(H_b/E⁺)` is a power of the generator times a power of complex
conjugation**: if the cyclotomic coordinate of `g₀` is the `k`-th power of the generator. -/
theorem layerAction_eq_conj_mul_pow (g₀ : Gal(Ω/E)) (δ : Bool) {k : ℕ}
    (hk : (cyc).rangeRestrict g₀ = D.generator ^ k) :
    layerAction (ℓ := p) b g₀ δ = layerAction b 1 δ * layerAction b D.gal false ^ k := by
  have h1 : layerAction (ℓ := p) b g₀ δ = layerAction b 1 δ * layerAction b g₀ false := by
    have h := layerAction_mul (ℓ := p) b (1 : Gal(Ω/E)) g₀ δ false
    rwa [one_mul, Bool.xor_false] at h
  have h2 : layerAction (ℓ := p) b g₀ false = layerAction b (D.gal ^ k) false := by
    apply (layerAction_eq_iff_class b).2
    refine layerClass_eq_iff.2 ⟨rfl, ?_⟩
    have hval : cyc g₀ = cyc D.gal ^ k := congrArg Subtype.val hk
    change cyc (g₀⁻¹ * D.gal ^ k) = 1
    rw [map_mul, map_inv, map_pow, hval, inv_mul_cancel]
  rw [h1, h2, layerAction_pow_false]

local notation "Sp" => placesDividing (layerField p E b) p
local notation "Tq" => layerPlacesAbove p E b D.q
local notation "conjT" => layerTwistAut b D.q (1 : Gal(Ω/E)) true
local notation "genT" => layerTwistAut b D.q D.gal false

/-- **The action of `Gal(H_b/E⁺)` on the minus quotient of the Selmer module**: the element `x`
acts as `sign(x) · γ^k`, `γ` the action of the generator and `k` an exponent of the cyclotomic
coordinate of `x`. -/
theorem mk_layerStab_smul (x : G) :
    ∃ k : ℕ, layerOverCM p E b x = D.generator ^ k ∧
      ∀ y : Sel layer Sp Tq,
        (QuotientAddGroup.mk (layerStab p b E D.q x • y) : Sel.Minus Sp Tq conjT) =
          (((layerLabelEquiv b x).val.2 : ℤˣ) : ℤ) •
            (Sel.minusAct Sp Tq conjT genT (layerTwistAut_mul_conj b D.q D.gal))^[k]
              (QuotientAddGroup.mk y) := by
  obtain ⟨g₀, δ, rfl⟩ := exists_layerAction b x
  obtain ⟨k, hk⟩ := D.cyclic ((cyc).rangeRestrict g₀)
  refine ⟨k, by rw [layerOverCM_action]; exact hk, fun y ↦ ?_⟩
  have hlab : ((layerLabelEquiv b (layerAction (ℓ := p) b g₀ δ)).val.2 : ℤˣ) =
      if δ then -1 else 1 := by
    rw [layerLabelEquiv_apply]
    cases δ <;> rfl
  have hstab : layerStab p b E D.q (layerAction b g₀ δ) = layerTwistAut b D.q 1 δ * genT ^ k := by
    rw [D.layerAction_eq_conj_mul_pow g₀ δ hk, map_mul, map_pow, layerStab_layerAction,
      layerStab_layerAction]
  have hcomm : genT ^ k * conjT = conjT * genT ^ k :=
    Commute.pow_left (layerTwistAut_mul_conj b D.q D.gal) k
  have hpow : (QuotientAddGroup.mk (genT ^ k • y) : Sel.Minus Sp Tq conjT) =
      (Sel.minusAct Sp Tq conjT genT (layerTwistAut_mul_conj b D.q D.gal))^[k]
        (QuotientAddGroup.mk y) := by
    rw [← Sel.minusAct_pow Sp Tq conjT genT _ k hcomm, Sel.minusAct_mk]
  rw [hstab, mul_smul, hlab]
  cases δ
  · have h1 : layerTwistAut b D.q (1 : Gal(Ω/E)) false = 1 := by
      rw [← layerStab_layerAction, layerAction_one_false, map_one]
    rw [h1, one_smul, hpow]
    simp
  · have hneg : ∀ z : Sel layer Sp Tq,
        (QuotientAddGroup.mk (conjT • z) : Sel.Minus Sp Tq conjT) = -QuotientAddGroup.mk z := by
      intro z
      rw [eq_neg_iff_add_eq_zero, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq_zero_iff]
      exact ⟨z, add_comm _ _⟩
    rw [hneg, hpow]
    simp

local notation "LayerGroup" => MonoidHom.range (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (p ^ b))
local notation "σ" => layerMinusSpecialization p E b
local notation "Qr" => ℤ_[p][X] ⧸ Ideal.span {(X ^ D.order - 1 : ℤ_[p][X])}
local notation "εq" => cyclicPresentationEquiv (O := ℤ_[p]) D.positive D.cyclic D.order_generator

/-- The map from `ℤ_p ⊗ Sel` to the module `Q ⊗ D.selmer` of the layer presentation: the class
in the minus quotient, with `X` acting as the generator. -/
def selToLayer : ℤ_[p] ⊗[ℤ] Sel layer Sp Tq →ₗ[ℤ_[p]] (Qr ⊗[ℤ_[p][X]] D.selmer) :=
  ((TensorProduct.mk ℤ_[p][X] Qr D.selmer 1).restrictScalars ℤ_[p]) ∘ₗ
    ((Module.AEval'.of (tensorEnd ℤ_[p]
      (Sel.minusAct Sp Tq conjT genT (layerTwistAut_mul_conj b D.q D.gal)))).toLinearMap ∘ₗ
    ((QuotientAddGroup.mk' (Sel.plusRange Sp Tq conjT)).toIntLinearMap.baseChange ℤ_[p]))

theorem selToLayer_tmul (r : ℤ_[p]) (y : Sel layer Sp Tq) :
    D.selToLayer (r ⊗ₜ y) = (1 : Qr) ⊗ₜ[ℤ_[p][X]] Module.AEval'.of (tensorEnd ℤ_[p]
      (Sel.minusAct Sp Tq conjT genT (layerTwistAut_mul_conj b D.q D.gal)))
        (r ⊗ₜ[ℤ] (QuotientAddGroup.mk y : Sel.Minus Sp Tq conjT)) := rfl

/-- **The dictionary between the two module structures**: the action of `x ∈ Gal(H_b/E⁺)` on
`ℤ_p ⊗ Sel` becomes multiplication by the minus specialisation of `x`. -/
theorem selToLayer_tensorAct (x : G) (y : ℤ_[p] ⊗[ℤ] Sel layer Sp Tq) :
    D.selToLayer (tensorAct ℤ_[p] (Sel layer Sp Tq) x y) =
      (εq).symm (σ (MonoidAlgebra.of ℤ G x)) • D.selToLayer y := by
  induction y using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv, smul_add]
  | tmul r y =>
    obtain ⟨k, hk, hact⟩ := D.mk_layerStab_smul x
    set s : ℤ := (((layerLabelEquiv b x).val.2 : ℤˣ) : ℤ) with hs
    set γ := Sel.minusAct Sp Tq conjT genT (layerTwistAut_mul_conj b D.q D.gal) with hγ
    set f : ℤ_[p][X] := C (s : ℤ_[p]) * X ^ k with hf
    have hscal : (εq).symm (σ (MonoidAlgebra.of ℤ G x)) = f • (1 : Qr) := by
      rw [RingEquiv.symm_apply_eq, layerMinusSpecialization_of, hk]
      have h1 : (f • (1 : Qr)) = Ideal.Quotient.mk _ f := by
        rw [Algebra.smul_def, mul_one]
        rfl
      rw [h1, cyclicPresentationEquiv_mk, hf, map_mul, evalGen_X_pow,
        show evalGen ℤ_[p] D.generator (C (s : ℤ_[p])) = MonoidAlgebra.single 1 (s : ℤ_[p]) from
          aeval_C _ _, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul, mul_one]
    rw [tensorAct_tmul, selToLayer_tmul, selToLayer_tmul, hscal, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one, TensorProduct.smul_tmul, hf, mul_smul, Module.AEval'.X_pow_smul_of,
      Module.AEval.C_smul]
    have h1 : (r ⊗ₜ[ℤ] (QuotientAddGroup.mk (layerStab p b E D.q x • y) : Sel.Minus Sp Tq conjT)) =
        (s : ℤ_[p]) • ((tensorEnd ℤ_[p] γ ^ k) •
          (r ⊗ₜ[ℤ] (QuotientAddGroup.mk y : Sel.Minus Sp Tq conjT))) := by
      rw [Module.End.smul_def, end_pow_apply, tensorEnd_iterate, hact y, TensorProduct.tmul_smul,
        Int.cast_smul_eq_zsmul]
    refine congrArg (fun n ↦ (1 : Qr) ⊗ₜ[ℤ_[p][X]] n) ?_
    exact (congrArg (Module.AEval'.of (tensorEnd ℤ_[p] γ)) h1).trans
      (map_smul (Module.AEval'.of (tensorEnd ℤ_[p] γ)) _ _)

end LayerRibetDatum

end New.OddPart.SelmerLayer
