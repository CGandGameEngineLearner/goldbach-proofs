module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.OnePointZMod

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.CombToNNRealTheory
open RadialMetricAction ResidueGeometry Function

variable {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}

section IsUniformLocal
variable {R : Type} [CommRing R] [Fintype R] {E : σ → MixedSampleSpace → R}

theorem updateGt (hE : IsUniformLocal fun ω δ => E δ ω) (hNeInProof : α ≠ γ) {β : R} (hβ : IsUnit β) (χ : R) :
    IsUniformLocal fun ω δ => update E α (fun ω => β * E α ω + χ * E γ ω) δ ω := by
  obtain ⟨β, rfl⟩ := hβ
  let e : (σ → R) ≃ (σ → R) :=
    { toFun := fun x => update x α (β * x α + χ * x γ)
      invFun := fun y => update y α (↑β⁻¹ * (y α - χ * y γ))
      left_inv := fun x => by simp [update_of_ne hNeInProof.symm]
      right_inv := fun y => by simp [update_of_ne hNeInProof.symm] }
  convert hE.comp (uniqueApplySymmApply e) using 1
  funext ω δ
  exact apply_update (fun _ (Z : MixedSampleSpace → R) => Z ω) E α _ δ

theorem coordGt_2 (hE : IsUniformLocal fun ω δ => E δ ω) (hNeInProof : α ≠ γ) : IsUniformLocal fun ω => (E α ω, E γ ω) :=
  hE.comp (cardEqFintypeCardCardSubtype ((Pi.evalAddMonoidHom (fun _ => R) α).prod (Pi.evalAddMonoidHom (fun _ => R) γ))
    fun x => ⟨update (fun _ => x.2) α x.1, by simp [update_of_ne hNeInProof.symm]⟩)
end IsUniformLocal

section ZModCarrier
variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

theorem exists_liftImpl {β χ : ZMod (p ^ n)} {s : ZMod p} (h : s * zMod_32 β = zMod_32 χ) :
    ∃ χ' : ZMod (p ^ n), χ = β * s.val + p * χ' := by
  have cast : ((β.val * s.val : ℤ) : ZMod p) = ((χ.val : ℤ) : ZMod p) := by
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]
    exact h
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 cast
  refine ⟨k, ?_⟩
  have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hk
  push_cast at this
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
  linear_combination this

theorem zModIdentity_34 (χ : ZMod (p ^ n)) : ∃ χ' : ZMod (p ^ n), χ = 1 * (zMod_32 χ).val + p * χ' := by
  refine ⟨(χ.val / p : ℕ), ?_⟩
  rw [zMod_32, ZMod.val_natCast, one_mul, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]

theorem isUnitZMod {s t : ZMod p} (h : s ≠ t) : IsUnit ((t.val : ZMod (p ^ n)) - s.val) := by
  have prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  have oneDivisibility : ¬ (p : ℤ) ∣ t.val - s.val := fun d => h (by
    simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 d)
  have := (ZMod.coe_int_isUnit_iff_isCoprime ((t.val : ℤ) - s.val) (p ^ n)).2 (by
    rw [Nat.cast_pow]
    exact (prime.irreducible.coprime_iff_not_dvd.2 oneDivisibility).pow_left)
  simpa using this
end ZModCarrier

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {E : σ → MixedSampleSpace → ZMod (p ^ n)}

def matrixZMod_5 (E : σ → MixedSampleSpace → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) (ω : MixedSampleSpace) : ZMod (p ^ n) := E α ω + s.val * E γ ω
def aevalNeIdeal (E : σ → MixedSampleSpace → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) : σ → MixedSampleSpace → ZMod (p ^ n) :=
  update E α (matrixZMod_5 E α γ s)
def mvPolynomialGtBit (E : σ → MixedSampleSpace → ZMod (p ^ n)) (α γ : σ) (s t : ZMod p) : σ → MixedSampleSpace → ZMod (p ^ n) :=
  update (aevalNeIdeal E α γ s) γ (matrixZMod_5 E α γ t)

section Algebra
omit [Fintype σ] [Fact p.Prime] [NeZero p]

theorem updateIdentity_5 (s : ZMod p) : aevalNeIdeal E α γ s = update E α fun ω => 1 * E α ω + s.val * E γ ω := by
  simp only [one_mul]
  rfl

theorem updateIdentity_16 (hNeInProof : α ≠ γ) (s t : ZMod p) : mvPolynomialGtBit E α γ s t = update (aevalNeIdeal E α γ s) γ
    fun ω => ((t.val : ZMod (p ^ n)) - s.val) * aevalNeIdeal E α γ s γ ω + 1 * aevalNeIdeal E α γ s α ω := by
  rw [mvPolynomialGtBit]
  congr 1
  funext ω
  simp only [aevalNeIdeal, matrixZMod_5, update_self, update_of_ne hNeInProof.symm]
  ring

theorem equivIdentity_17 (hNeInProof : α ≠ γ) (s t : ZMod p) : mvPolynomialGtBit E α γ t s ∘ Equiv.swap α γ = mvPolynomialGtBit E α γ s t := by
  funext δ
  rcases eq_or_ne δ α with rfl | hα
  · simp [mvPolynomialGtBit, aevalNeIdeal, update_of_ne hNeInProof]
  rcases eq_or_ne δ γ with rfl | hγ
  · simp [mvPolynomialGtBit, aevalNeIdeal, update_of_ne hNeInProof]
  · simp [mvPolynomialGtBit, aevalNeIdeal, Equiv.swap_apply_of_ne_of_ne hα hγ, update_of_ne hα, update_of_ne hγ]
end Algebra

variable (hE : IsUniformLocal fun ω δ => E δ ω) (hNeInProof : α ≠ γ)
include hE hNeInProof

omit [Fact p.Prime] in
theorem zModInfty (s : ZMod p) : IsUniformLocal fun ω δ => aevalNeIdeal E α γ s δ ω :=
  updateIdentity_5 (E := E) s ▸ updateGt hE hNeInProof isUnit_one _

theorem equivProdProdProdComm {s t : ZMod p} (h : s ≠ t) : IsUniformLocal fun ω δ => mvPolynomialGtBit E α γ s t δ ω :=
  updateIdentity_16 (E := E) hNeInProof s t ▸ updateGt (zModInfty hE hNeInProof s) hNeInProof.symm (isUnitZMod h) _

variable {W : ResidueGeometry.ResidueGaussianGeometry p} {η : ℝ} {Λ : Finset ℝ} (𝒥 : ResidueGeometry.ExpSymSubmoduleValuationSubringData W n η Λ) {w : σ × Λ × Fin n → ℝ≥0}

theorem combIdentity_8 {β : ZMod (p ^ n)} (hβ : IsUnit β) (χ : ZMod (p ^ n))
    (h : ∀ l m, subMembership (fun j => w (α, l, j)) m ≤ subMembership (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb E w := by
  obtain ⟨β, rfl⟩ := hβ
  simpa using 𝒥.mvPolynomialDvdAeval E w α γ β χ 0 hNeInProof hE h

theorem combIdentity_3 {β χ χ' : ZMod (p ^ n)} (hβ : IsUnit β) {s : ZMod p} (hs : χ = β * s.val + p * χ')
    (h : ∀ l m, subMembership (fun j => w (α, l, j)) (m + 1) ≤ subMembership (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb (aevalNeIdeal E α γ s) w := by
  obtain ⟨β, rfl⟩ := hβ
  rw [← 𝒥.mvPolynomialDvdAeval (aevalNeIdeal E α γ s) w α γ β χ' 1 hNeInProof (zModInfty hE hNeInProof s) h, aevalNeIdeal, update_idem]
  congr 2
  funext ω
  simp only [hs, matrixZMod_5, update_self, update_of_ne hNeInProof.symm, Fin.val_one, pow_one]
  ring

theorem combIdentity_7 (s : ZMod p) (h : ∀ l m, subMembership (fun j => w (α, l, j)) m ≤ subMembership (fun j => w (γ, l, j)) m) :
    𝒥.comb (aevalNeIdeal E α γ s) w = 𝒥.comb E w := by
  rw [updateIdentity_5, combIdentity_8 hE hNeInProof 𝒥 isUnit_one _ h]

theorem combIdentity_6 {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, subMembership (fun j => w (γ, l, j)) m ≤ subMembership (fun j => w (α, l, j)) m) :
    𝒥.comb (aevalNeIdeal E α γ s) w = 𝒥.comb (mvPolynomialGtBit E α γ s t) w := by
  rw [updateIdentity_16 hNeInProof, combIdentity_8 (zModInfty hE hNeInProof s) hNeInProof.symm 𝒥 (isUnitZMod hst) _ h]

theorem combIdentity_5 {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, subMembership (fun j => w (γ, l, j)) m ≤ subMembership (fun j => w (α, l, j)) m) :
    𝒥.comb (aevalNeIdeal E α γ t) w = 𝒥.comb (mvPolynomialGtBit E α γ s t) fun q => w (Equiv.swap α γ q.1, q.2) := by
  rw [combIdentity_6 hE hNeInProof 𝒥 hst.symm h, ← equivIdentity_17 hNeInProof s t]
  exact 𝒥.sub _ (Equiv.swap α γ).toEmbedding w (equivProdProdProdComm hE hNeInProof hst.symm) fun q hq =>
    absurd ((Equiv.swap α γ).surjective q.1) hq

end ArithmeticProofFramework.Ultralimits.CombToNNRealTheory
