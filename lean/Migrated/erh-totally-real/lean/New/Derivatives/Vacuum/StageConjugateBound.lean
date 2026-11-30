import Lib.Shimura.GoodReduction.ConjugateBound
import New.Derivatives.Vacuum.VacuumFromStage
import New.Derivatives.Vacuum.HostSectionExistence

/-!
# The conjugates of the readings of a stage vacuum are bounded

For a theta model `M : ERH.ThetaModel P s` of one stage of the tower, the rational readings
`ratShift γ M.F_vac 0` of its vacuum theta function are algebraic numbers (field `frame` of the
model). This file proves that all their conjugates are bounded by one constant
(`ERH.ThetaModel.exists_stage_bound`), from the general statement
`New.ThetaTori.exists_forall_norm_ringHom_thetaShift_le` on theta functions with algebraic values at
torsion points; no algebraic variety and no conjugate torus enters.

Consequences, for every totally real `k`:

* `New.Parameters.hasIntegralVacuum_of_thetaModel`: a family of theta models with primitive
  readings gives `P.HasIntegralVacuum` (the hypothesis `h_arch` of
  `New.Parameters.hasIntegralVacuum_of_stage_bound` is discharged);
* `ERH.hasScaledHostSection_of_thetaModel`: one theta model gives `ERH.HasScaledHostSection P`,
  the hypothesis `h_host` of `ERH.main_of_thetaModel_hostSection`.
-/

open NumberField ComplexConjugate

noncomputable section

namespace New

open Complex Space WeilData ThetaTori stdLattice

section Stage

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The real image of a rational vector is a point of finite order modulo the lattice of the
stage. -/
lemma realImage_mem_torsionPoints (γ : n → E) :
    realImage γ ∈ torsionPoints (realLattice E n) := by
  obtain ⟨N, hN, hN_mem⟩ := exists_forall_mul_mem_Ô (finiteImage γ)
  refine ⟨N, hN, mem_realLattice.2 ⟨(N : E) • γ, ?_, ?_⟩⟩
  · rw [mem_idealLattice, map_smul, ← algebraMap_smul (𝔸f E)]
    intro i
    simpa [Pi.smul_apply, smul_eq_mul] using hN_mem i
  · funext x
    simp [realImage_apply, mul_div_assoc]

omit [DecidableEq n] in
/-- A point of finite order modulo the lattice of the stage is the real image of a rational
vector. -/
lemma exists_realImage_eq_of_mem_torsionPoints {x : InfinitePlace E × n → ℂ}
    (hx : x ∈ torsionPoints (realLattice E n)) : ∃ γ : n → E, realImage γ = x := by
  obtain ⟨m, hm, hmx⟩ := hx
  obtain ⟨γ, -, hγ⟩ := mem_realLattice.1 hmx
  refine ⟨(m : E)⁻¹ • γ, ?_⟩
  funext y
  simpa [realImage_apply, mul_div_assoc, hm, inv_mul_eq_iff_eq_mul₀] using congrFun hγ y

/-- The standard Hermitian form and the canonical multiplier of `conj (Φ traceOne)` are of ample
type for the lattice of the stage: the multiplier has order two on the lattice. -/
lemma isAmpleType_realLattice
    {b : (InfinitePlace E × n → ℂ) →L[ℂ] InfinitePlace E × n → ℂ}
    (hb : ∀ (u : InfinitePlace E × n → ℂ) (x : InfinitePlace E × n),
      b u x = conj (Φ x.1 (traceOne : E)) * u x) :
    IsAmpleType (L := realLattice E n) (fockForm (InfinitePlace E × n))
      (canonicalMultiplier (fockForm (InfinitePlace E × n)) b) := by
  refine ⟨isAppellHumbert_realLattice hb, isPosRiemann_fockForm, 2, two_ne_zero, fun l hl ↦ ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.1 hl
  obtain ⟨j, -, hj⟩ := exists_semichar_finiteImage_eq_neg_one_zpow hγ
  rw [canonicalMultiplier_realImage hb, hj, inv_pow, ← zpow_natCast, ← zpow_mul]
  rw [Even.neg_one_zpow ⟨j, by push_cast; ring⟩, inv_one]

/-- **Bounded conjugates of the readings of a stage.** Let `V` be a standard space over a CM field
with Weil data and `a` a scalar. If the rational readings `ratShift γ (a • entireTheta vac) 0` are
all algebraic, their conjugates under the field endomorphisms of `ℂ` are bounded by one
constant. -/
theorem Space.exists_norm_ringHom_ratShift_le {ε : n → ℤˣ} (V : Space E n ε) [V.IsStd] (a : ℂ)
    (h_alg : ∀ γ : n → E, IsAlgebraic ℚ (ratShift γ (a • entireTheta V.vacElem) 0)) :
    ∃ M₀ : ℝ, ∀ (σ : ℂ →+* ℂ) (γ : n → E),
      ‖σ (ratShift γ (a • entireTheta V.vacElem) 0)‖ ≤ M₀ := by
  let b : (InfinitePlace E × n → ℂ) →L[ℂ] InfinitePlace E × n → ℂ :=
    .pi fun x ↦ conj (Φ x.1 (traceOne : E)) • .proj x
  have hb (u : InfinitePlace E × n → ℂ) (x : InfinitePlace E × n) :
      b u x = conj (Φ x.1 (traceOne : E)) * u x := rfl
  let B : LatticeForm (realLattice E n) := fockForm (InfinitePlace E × n)
  have h_mem : a • entireTheta V.vacElem ∈ B.thetaSpace (canonicalMultiplier B b) :=
    (mem_thetaSpace_iff_isThetaFunction hb).2 (V.isThetaFunction_iff.2 ⟨a, rfl⟩)
  obtain ⟨M₀, hM₀⟩ := exists_forall_norm_ringHom_thetaShift_le (isAmpleType_realLattice hb) h_mem
    (fun x : torsionPoints (realLattice E n) ↦ by
      obtain ⟨γ, hγ⟩ := exists_realImage_eq_of_mem_torsionPoints x.2
      rw [← hγ]
      exact h_alg γ)
  exact ⟨M₀, fun σ γ ↦ hM₀ σ ⟨realImage γ, realImage_mem_torsionPoints γ⟩⟩

end Stage

end New

namespace ERH.ThetaModel

open New New.Space New.WeilData New.stdLattice

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : New.Parameters k} {s : ℕ}

/-- The rational readings of the vacuum theta function of a theta model are algebraic numbers. -/
theorem isAlgebraic_ratShift_F_vac (M : ERH.ThetaModel P s) (γ : Unit → P.E s) :
    IsAlgebraic ℚ (ratShift γ M.F_vac 0) := by
  set V := stdSpace (P.E s) Unit with hV
  have h := M.frame.2.2 V (finiteImage (-γ)) 0
  rw [Fintype.card_unit, pow_one] at h
  have h_read : ratShift γ M.F_vac 0 = M.a * V.vacElem (finVec (finiteImage (-γ))) := by
    have h1 : ratShift γ (entireTheta V.vacElem) =
        entireTheta (V.ϱ (finVec (finiteImage (-γ))) V.vacElem) := by
      rw [V.entireTheta_rho, neg_neg]
    change ratShift γ (M.a • entireTheta V.vacElem) 0 = _
    rw [map_smul, h1]
    simp [entireTheta, Fock.realVac]
  have h_coeff : MvPowerSeries.coeff 0
      (M.a • V.jetSeriesPi M.s_upper (V.finHeisenbergOp (finiteImage (-γ)) V.vacElem)) =
      semichar (finiteImage (-γ)) * ratShift γ M.F_vac 0 := by
    rw [h_read, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_jetSeriesPi,
      projReal_eq_self_of_mem_finitePart (finHeisenbergOp_mem_finitePart _ vacElem_mem_finitePart)]
    simp [Space.finHeisenbergOp]
    ring
  rw [h_coeff] at h
  obtain ⟨j, hj, hζ⟩ := (isOfFinOrder_semichar (finiteImage (-γ))).exists_pow_eq_one
  have hζ_alg : IsAlgebraic ℚ (semichar (finiteImage (-γ))) :=
    ThetaTori.isAlgebraic_of_pow_eq_one hj.ne' hζ
  have hζ_ne : semichar (finiteImage (-γ)) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hj.ne'] at hζ
    exact zero_ne_one hζ
  have h_eq : ratShift γ M.F_vac 0 =
      (semichar (finiteImage (-γ)))⁻¹ * (semichar (finiteImage (-γ)) * ratShift γ M.F_vac 0) := by
    rw [← mul_assoc, inv_mul_cancel₀ hζ_ne, one_mul]
  rw [h_eq]
  exact hζ_alg.inv.mul h

/-- **The stage bound of a theta model.** All the conjugates of all the rational readings of the
vacuum theta function of a theta model are bounded by one constant. -/
theorem exists_stage_bound (M : ERH.ThetaModel P s) :
    ∃ M₀ : ℝ, ∀ (σ : ℂ ≃+* ℂ) (γ : Unit → P.E s), ‖σ (ratShift γ M.F_vac 0)‖ ≤ M₀ := by
  obtain ⟨M₀, h⟩ := (stdSpace (P.E s) Unit).exists_norm_ringHom_ratShift_le M.a
    (fun γ ↦ M.isAlgebraic_ratShift_F_vac γ)
  exact ⟨M₀, fun σ γ ↦ h (σ : ℂ →+* ℂ) γ⟩

end ERH.ThetaModel

open New in
/-- **The integral vacuum of every stage from the theta models alone.** A family of theta models
with primitive readings gives `P.HasIntegralVacuum`, for every totally real `k`. -/
theorem New.Parameters.hasIntegralVacuum_of_thetaModel {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : New.Parameters k} (M : ∀ s : ℕ, ERH.ThetaModel P s)
    (h_prim : ∀ (s p : ℕ) [Fact p.Prime] [PadicPlace p],
      ∃ γ : Unit → P.E s, ‖ιₚ (ratShift γ (M s).F_vac 0)‖ = 1) :
    P.HasIntegralVacuum := by
  obtain ⟨M₀, h⟩ := (M 0).exists_stage_bound
  exact New.Parameters.hasIntegralVacuum_of_stage_bound M h_prim 0 h

/-- **One theta model gives the scaled host section.** For every totally real `k`, a theta model of
one stage gives `ERH.HasScaledHostSection P`. -/
theorem ERH.hasScaledHostSection_of_thetaModel {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : New.Parameters k} {s₀ : ℕ} (M : ERH.ThetaModel P s₀) :
    ERH.HasScaledHostSection P := by
  obtain ⟨M₀, h⟩ := M.exists_stage_bound
  exact ERH.hasScaledHostSection_of_stage_bound M h

end
