import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.Specialization.GrpOverMemArithmetic
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.Specialization.GrpOverMemSubmodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.Specialization.MvPolynomialEqArithmetic

section

noncomputable section

namespace ExplicitBounds.DepRelTheory

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial ExplicitBounds.DepFactTheory
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

private theorem xMemArithmetic {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type}
    {n k j : ℕ} {rel : Pt p κ (idealMvPowerSeries K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
    {U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n} {x : idealMvPowerSeries K fun _ : ι => n}
    (h₁ : x ∈ submoduleDep p (fun _ : ι => n) K 1 k) (h₂ : x ∈ submoduleDep p (fun _ : ι => n) K τ (γ j))
    (h₃ : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ Arithmetic.submoduleInProof_15 p K n k rel ⊔
      Arithmetic.null p K n k rel τ γ U j) * submoduleDep p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic.null p K n k rel τ γ U (j + 1) :=
  Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h₁, h₂⟩, (Submodule.mem_iInf _).2 h₃⟩)

private theorem arithmeticMembership_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type}
    {n k d kkImpl : ℕ} {rel : Pt p κ (idealMvPowerSeries K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
    {U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n} (F : ℕ → idealMvPowerSeries K fun _ : ι => n) (hd : 1 ≤ d)
    (hk : 2 * kkImpl ≤ k)
    (h₀ : F 0 ∈ (Arithmetic.null p K n k rel τ γ U 1 ⊔ Arithmetic.submoduleInProof_15 p K n k rel) *
      submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ))
    (hstepImpl : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ Arithmetic.submoduleInProof_15 p K n k
        rel ⊔
      Submodule.span K {F j}) * submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ))
    (hdegImpl : ∀ j, 1 ≤ j → j ≤ d → F j ∈ submoduleDep p (fun _ : ι => n) K 1 (k : ℝ) ∧
      F j ∈ submoduleDep p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ Arithmetic.null p K n k rel τ γ U (d + 1) := by
  have hkkImpl : submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ) ≤ submoduleDep p _ K 1 (k : ℝ) :=
    depBound (by exact_mod_cast (by omega : kkImpl ≤ k))
  suffices ∀ j, 1 ≤ j → j ≤ d → F j ∈ Arithmetic.null p K n k rel τ γ U (j + 1) from this d hd le_rfl
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _ hjd
    obtain ⟨hNatDegreeIdentity_5, hTotalDegreeIdentity_2⟩ := hdegImpl (j + 1) (by omega) hjd
    refine xMemArithmetic hNatDegreeIdentity_5 hTotalDegreeIdentity_2 fun f => ?_
    set S := Submodule.span K {U (j + 1) f} ⊔ Arithmetic.submoduleInProof_15 p K n k rel ⊔
      Arithmetic.null p K n k rel τ γ U (j + 1)
    have hF : Submodule.span K {F j} * submoduleDep p _ K 1 (kkImpl : ℝ) ≤ S * submoduleDep p _ K 1 (k : ℝ) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · calc Submodule.span K {F 0} * submoduleDep p _ K 1 (kkImpl : ℝ)
            ≤ (Arithmetic.null p K n k rel τ γ U 1 ⊔ Arithmetic.submoduleInProof_15 p K n k rel) * submoduleDep p _ K 1 (kkImpl : ℝ) *
                submoduleDep p _ K 1 (kkImpl : ℝ) :=
              mul_le_mul' ((Submodule.span_singleton_le_iff_mem _ _).2 h₀) le_rfl
          _ = (Arithmetic.null p K n k rel τ γ U 1 ⊔ Arithmetic.submoduleInProof_15 p K n k rel) *
                (submoduleDep p _ K 1 (kkImpl : ℝ) * submoduleDep p _ K 1 (kkImpl : ℝ)) := mul_assoc _ _ _
          _ ≤ S * submoduleDep p _ K 1 (k : ℝ) :=
              mul_le_mul' (sup_le le_sup_right (le_sup_right.trans le_sup_left))
                ((depBound_8 _ _).trans (depBound (by exact_mod_cast (by omega : kkImpl + kkImpl ≤ k))))
      · exact mul_le_mul'
          ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega)) |>.trans le_sup_right) hkkImpl
    have hle : (Submodule.span K {U (j + 1) f} ⊔
        Arithmetic.submoduleInProof_15 p K n k rel ⊔ Submodule.span K {F j}) *
        submoduleDep p _ K 1 (kkImpl : ℝ) ≤ S * submoduleDep p _ K 1 (k : ℝ) := by
      rw [Submodule.sup_mul]
      exact sup_le (mul_le_mul' le_sup_left hkkImpl) hF
    exact hle (hstepImpl j (by omega) f)

theorem arithmeticMembership_3 (p : ℕ) [Fact p.Prime] (d r m k kkImpl : ℕ) (τ : Arithmetic.modularFormCard.LtImpl r → ℝ) (γ : ℕ →
    ℝ)
    (g : ℕ → ℕ) (F : ℕ → idealMvPowerSeries (PrimeFieldClosure p) (arithmeticInProof_87 d r m)) (hd : 1 ≤ d) (hk : 2 * kkImpl ≤ k)
    (h₀ : F 0 ∈ (Arithmetic.modularFormCard.submoduleInProof_180 p (PrimeFieldClosure p) d r m k τ γ g 1 ⊔ submoduleArithmetic_4 p (PrimeFieldClosure p) d r m
        k) *
      submoduleDep p (arithmeticInProof_87 d r m) _ 1 (kkImpl : ℝ))
    (hstepImpl : ∀ j < d, F (j + 1) ∈
      (Submodule.span (PrimeFieldClosure p)
        {(∏ i, grpOver p (arithmeticInProof_87 d r m) _ (X (Arithmetic.modularFormCard.LtImpl.c, i))) ^
          (g (j + 1))} ⊔
          submoduleArithmetic_4 p (PrimeFieldClosure p) d r m k ⊔ Submodule.span (PrimeFieldClosure p) {F j}) *
        submoduleDep p (arithmeticInProof_87 d r m) _ 1 (kkImpl : ℝ))
    (hdegImpl : ∀ j, 1 ≤ j → j ≤ d → F j ∈ submoduleDep p (arithmeticInProof_87 d r m) _ 1 (k : ℝ) ∧
      F j ∈ submoduleDep p (arithmeticInProof_87 d r m) _ (fun x => τ x.1) (γ j)) :
    F d ∈ Arithmetic.modularFormCard.submoduleInProof_180 p (PrimeFieldClosure p) d r m k τ γ g (d + 1) :=
  arithmeticMembership_2 F hd hk h₀ (fun j hj _ => hstepImpl j hj) hdegImpl

theorem arithmeticInProof_39 : Arithmetic.modularFormCard.CardPrimeCondition := by
  intro s l m κ d r k hC hd hr hl hk p _ hp τ hτ
  obtain ⟨hr₂, hκ, -⟩ := smallBound s l m κ d r hd hr
  obtain ⟨h, δ, h0, hh, hδ, hcert⟩ := hC p (PrimeFieldClosure p) (r ^ 2) (by omega) (by omega)
  refine ⟨univErase_7 d κ δ, explicitBounds_68 d κ, ?_⟩
  rw [← mvPolynomialEqArithmetic_2 (PrimeFieldClosure p) d r κ δ h]
  exact arithmeticMembership_3 p d r m k (Arithmetic.modularFormCard.powEqMul d r s l m κ / 2) τ (Arithmetic.modularFormCard.gam d r s l m κ τ)
      (Arithmetic.modularFormCard.germFilter d s l m κ)
    (fun j => grpOver p (arithmeticInProof_87 d r m) _ (mvPolynomialInProof_43 (PrimeFieldClosure p) d r h κ δ j)) hd (by omega)
    (grpOverMemArithmetic s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ hcert τ hτ)
    (fun j hj => grpOverMemSubmodule_11 s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ j hj)
    fun j hj₁ hj₂ =>
      have hF := grpOverMemSubmoduleDep_16 s l m κ d r hd hr p h δ hh hδ τ hτ j hj₁ hj₂
      ⟨qMemDep hF.1 (by exact_mod_cast hk), hF.2⟩

end ExplicitBounds.DepRelTheory
