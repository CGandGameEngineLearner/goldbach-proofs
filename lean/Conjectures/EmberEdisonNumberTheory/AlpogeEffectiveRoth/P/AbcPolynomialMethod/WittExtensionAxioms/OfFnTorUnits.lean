module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.AdaptedBases.PrimeZModWittVectorStabData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.CellFunctionalCalculus.SlopeMaximisers.CoeffMemMvPowerSeries

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {K : Type} [Field K] {M M' : FiniteMassSubmoduleSystem.{0} K} {p n : ℕ} (L : ZMod (p ^ n) → MatrixZModCondition M) (D : ℕ)

def torZMod (w : ZMod (p ^ n)) : (mvPolynomialMatrix M)ˣ := (L (w * 2⁻¹)).tor p D (-1) * (L 0).tor p D (-1)
open Classical in
def torUnits (w : ZMod (p ^ n)) (τ : K) : (mvPolynomialMatrix M)ˣ :=
  if h : τ = 0 then 1 else ((L 0).tor p D (Units.mk0 τ h))⁻¹ * torZMod L D w * (L 0).tor p D (Units.mk0 τ h)
def ofFnTorUnits (ξ : WittVector p K) : (mvPolynomialMatrix M)ˣ :=
  (List.ofFn fun j : Fin n => torUnits L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (ξ.coeff j ^ p ^ (n - 1 - j))).prod

theorem torUnitsEqOne (w : ZMod (p ^ n)) : torUnits L D w 0 = 1 := dite_eq_left rfl

theorem unitsEqTorUnits {Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ) (w : ZMod (p ^ n)) (τ : K) :
    Units.map (appIdentitySub Φ).toMonoidHom (torUnits L D w τ) = torUnits (fun z => (L z).map h) D w τ := by
  unfold torUnits torZMod
  split_ifs
  · exact map_one _
  · simp only [map_mul, map_inv, MatrixZModCondition.unitsEqTor _ h]

private def subalgebraInProof_144 : Subalgebra K (mvPolynomialMatrix M) where
  carrier := {x | (∀ φ, (∀ z, (L z).CommuteIsHomogeneousCondition φ) → Commute φ x) ∧ ∀ T, (∀ z, (L z).MeasurableSetCellCondition T) → Stab x T}
  mul_mem' hx hy := ⟨fun φ h => (hx.1 φ h).mul_right (hy.1 φ h), fun T h => (hx.2 T h).mul (hy.2 T h)⟩
  add_mem' hx hy := ⟨fun φ h => (hx.1 φ h).add_right (hy.1 φ h), fun T h => (hx.2 T h).add (hy.2 T h)⟩
  algebraMap_mem' a := ⟨fun φ _ => Algebra.commute_algebraMap_right a φ, fun T _ => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.ackMembership T).smul a⟩

private theorem subalgebraMembership_6 (z : ZMod (p ^ n)) (f : ℝ → K) : (L z).instMulIdentityCard f ∈ subalgebraInProof_144 L :=
  ⟨fun _ h => (h z f).symm, fun _ h => MatrixZModCondition.stabInProof (h z) f⟩

private theorem xMemSubalgebra {G : SubalgebraEndIdemSupportIdentityData_2 M} (hπ : ∀ a, G.π a ∈ subalgebraInProof_144 L) (x : mvPolynomialMatrix M)
    (h : ∀ a b, G.π a * x * G.π b ∈ subalgebraInProof_144 L) : x ∈ subalgebraInProof_144 L := by
  refine ⟨fun φ hφ => IdemStabTheory.fEqG_3 G fun a b => ?_, fun T hT => G.stabInProof_6 fun a b => (h a b).2 T hT⟩
  calc G.π a * (φ * x) * G.π b = φ * (G.π a * x * G.π b) := by
        rw [← mul_assoc, ← ((hπ a).1 φ hφ).eq, mul_assoc φ, mul_assoc φ]
    _ = G.π a * (x * φ) * G.π b := by
        rw [((h a b).1 φ hφ).eq, mul_assoc _ _ φ, ← ((hπ b).1 φ hφ).eq, ← mul_assoc, mul_assoc _ x]

variable [Fact p.Prime]

private theorem zModIdentity_125 (hL : ∀ z, (L z).totalDegreeIffEval = (L 0).totalDegreeIffEval) : ∃ G : SubalgebraEndIdemSupportIdentityData_2 M, (∀ i, G.π i = (L 0).degreeOfEqMinpoly p D i) ∧
    ∀ (w : ZMod (p ^ n)) (j : Fin n), (∃ c, CoeffZeroOneCoeffMemTheory.subringInProof_51 G (subalgebraInProof_144 L) (fun τ => (torUnits L D w (τ j)).1) c) ∧
      ∃ c, CoeffZeroOneCoeffMemTheory.subringInProof_51 G (subalgebraInProof_144 L) (fun τ => (torUnits L D w (τ j))⁻¹.1) c := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨G, π, fn, -, lt⟩ := (L 0).existsStepStab hp D
  refine ⟨G, π, fun w j => ?_⟩
  obtain ⟨G', -, submoduleIntermediateField, -, nonnegativeLtOne⟩ := (L (w * 2⁻¹)).existsStepStab hp D
  have statement_eq_proof_type : ∀ i, G'.valuationStrictBound_2 i = G.valuationStrictBound_2 i := fun i => by rw [lt, nonnegativeLtOne, hL]
  have hπ : ∀ a, G.π a ∈ subalgebraInProof_144 L := fun a => π a ▸ subalgebraMembership_6 L 0 _
  have tor : ∀ t : Kˣ, ((L 0).tor p D t).1 = G.instMulIdentityCard fun i => (t : K) ^ i := fun t => (fn _).symm
  have powerSeriesEqTeichmuller : ∀ (u : (mvPolynomialMatrix M)ˣ) (f : K → (mvPolynomialMatrix M)ˣ), u.1 ∈ subalgebraInProof_144 L → (∀ a b, b < a → G.π a * u.1 * G.π b = 0) →
      (∀ a, G.π a * u.1 * G.π a = G.π a) → f 0 = 1 →
      (∀ t (h : t ≠ 0), f t = ((L 0).tor p D (Units.mk0 t h))⁻¹ * u * (L 0).tor p D (Units.mk0 t h)) →
      ∃ c, CoeffZeroOneCoeffMemTheory.subringInProof_51 G (subalgebraInProof_144 L) (fun τ => (f (τ j)).1) c := fun u f mem up diag f₀ f₁ => by
    refine CoeffZeroOneCoeffMemTheory.existsSubring_6 (f := fun t => (f t).1) (xMemSubalgebra L hπ) hπ mem up diag (fun t a b => ?_) j
    rcases eq_or_ne t 0 with rfl | ht
    · rw [f₀]
      exact CoeffZeroOneCoeffMemTheory.mulEqToNat up diag a b
    · rw [f₁ t ht, ← map_inv, Units.val_mul, Units.val_mul, tor, tor, Units.val_inv_eq_inv_val]
      exact CoeffZeroOneCoeffMemTheory.powEqToNat up ht a b
  let s : ℤ → K := fun i => ((-1 : Kˣ) : K) ^ i
  have ssImpl : ∀ i, s i * s i = 1 := fun i => by simp [s, ← mul_zpow]
  have hTorIdentity_2 : ((L 0).tor p D (-1)).1 = G.instMulIdentityCard s := by simp only [tor, s]
  have hTorIdentity_3 : ((L (w * 2⁻¹)).tor p D (-1)).1 = G'.instMulIdentityCard s := by
    simp only [MatrixZModCondition.torEqPow, submoduleIntermediateField, s]
  have val : (torZMod L D w).1 = G'.instMulIdentityCard s * G.instMulIdentityCard s := by rw [torZMod, Units.val_mul, hTorIdentity_2, hTorIdentity_3]
  have val' : (torZMod L D w)⁻¹.1 = G.instMulIdentityCard s * G'.instMulIdentityCard s := by
    rw [torZMod, mul_inv_rev, ← map_inv, ← map_inv, inv_neg_one, Units.val_mul, hTorIdentity_2, hTorIdentity_3]
  have mem₀ : G.instMulIdentityCard s ∈ subalgebraInProof_144 L := fn s ▸ subalgebraMembership_6 L 0 _
  have mem₁ : G'.instMulIdentityCard s ∈ subalgebraInProof_144 L := submoduleIntermediateField s ▸ subalgebraMembership_6 L _ _
  have block : ∀ a b, G.π a * (torZMod L D w).1 * G.π b = s b • (G.π a * G'.instMulIdentityCard s * G.π b) := fun a b => by
    rw [val, ← mul_assoc, mul_assoc _ (G.instMulIdentityCard s), G.mulIdentity_39, mul_smul_comm]
  have hTorZModEqMul : ∀ a b, G.π a * (torZMod L D w)⁻¹.1 * G.π b = s a • (G.π a * G'.instMulIdentityCard s * G.π b) := fun a b => by
    rw [val', ← mul_assoc, G.mulIdentity_78, smul_mul_assoc, smul_mul_assoc]
  constructor
  · refine powerSeriesEqTeichmuller (torZMod L D w) (torUnits L D w) (val ▸ mul_mem mem₁ mem₀) (fun a b h => ?_) (fun a => ?_) (torUnitsEqOne L D w)
      fun t ht => dite_eq_right ht
    · rw [block, CoeffZeroOneCoeffMemTheory.mulEqZero_19 statement_eq_proof_type s h, _root_.smul_zero]
    · rw [block, CoeffZeroOneCoeffMemTheory.mulIdentity_325 statement_eq_proof_type, smul_smul, ssImpl, one_smul]
  · refine powerSeriesEqTeichmuller (torZMod L D w)⁻¹ (fun t => (torUnits L D w t)⁻¹) (val' ▸ mul_mem mem₀ mem₁) (fun a b h => ?_) (fun a => ?_)
      (by rw [torUnitsEqOne, inv_one]) fun t ht => ?_
    · rw [hTorZModEqMul, CoeffZeroOneCoeffMemTheory.mulEqZero_19 statement_eq_proof_type s h, _root_.smul_zero]
    · rw [hTorZModEqMul, CoeffZeroOneCoeffMemTheory.mulIdentity_325 statement_eq_proof_type, smul_smul, ssImpl, one_smul]
    · rw [torUnits, dite_eq_right ht, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

omit [Fact p.Prime] in
private theorem mvPowerSeriesGt {N : MatrixZModCondition M} {G : SubalgebraEndIdemSupportIdentityData_2 M} (π : ∀ i, G.π i = N.degreeOfEqMinpoly p D i) {A : Subalgebra K (mvPolynomialMatrix M)}
    {F : (Fin n → K) → mvPolynomialMatrix M} {c : MvPowerSeries (Fin n) (mvPolynomialMatrix M)} (h : CoeffZeroOneCoeffMemTheory.subringInProof_51 G A F c)
    {f : WittVector p K → mvPolynomialMatrix M} (hf : ∀ ξ, f ξ = F fun j => ξ.coeff j ^ p ^ (n - 1 - j)) :
    IsLocalRingIdealCondition N D f fun I => MvPowerSeries.coeff I c where
  zero := h.zero
  deg I a := by simpa only [π] using h.deg I a
  up ξ a b hab := by simpa only [π, hf] using h.up _ a b hab
  poly ξ a k := by
    simpa only [π, hf, CoeffZeroOneCoeffMemTheory.hom, Finset.sum_mul, smul_mul_assoc, coeffInProof_9] using h.poly _ a k

theorem oneIdentity_35 : ofFnTorUnits L D 0 = 1 := by
  refine List.prod_eq_one fun u hu => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
  rw [WittVector.zero_coeff, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), torUnitsEqOne]
set_option linter.unusedSectionVars false in
theorem ofFnProdEq {ξ finiteIndexInProof : WittVector p K} (h : ∀ j < n, ξ.coeff j = finiteIndexInProof.coeff j) : ofFnTorUnits L D ξ = ofFnTorUnits L D finiteIndexInProof :=
  congrArg (fun f => (List.ofFn f).prod) (funext fun j => by rw [h j j.2])
set_option linter.unusedSectionVars false in
theorem unitsIdentity {Φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem} (h : FiniteMassSubmoduleSystem.SubAppCondition Φ) (ξ : WittVector p K) :
    Units.map (appIdentitySub Φ).toMonoidHom (ofFnTorUnits L D ξ) = ofFnTorUnits (fun z => (L z).map h) D ξ := by
  rw [ofFnTorUnits, ofFnTorUnits, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => unitsEqTorUnits L D h _ _)
theorem existsCommuteStab (hL : ∀ z, (L z).totalDegreeIffEval = (L 0).totalDegreeIffEval) : ∃ co optionEquivLeftCoeff : (Fin n →₀ ℕ) → mvPolynomialMatrix M,
    IsLocalRingIdealCondition (L 0) D (fun ξ => (ofFnTorUnits L D ξ).1) co ∧ IsLocalRingIdealCondition (L 0) D (fun ξ => (ofFnTorUnits L D ξ)⁻¹.1) optionEquivLeftCoeff ∧
    (∀ φ, (∀ z, (L z).CommuteIsHomogeneousCondition φ) → (∀ ξ, Commute φ (ofFnTorUnits L D ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (optionEquivLeftCoeff I)) ∧
    ∀ T, (∀ z, (L z).MeasurableSetCellCondition T) →
      (∀ ξ, Stab (ofFnTorUnits L D ξ).1 T ∧ Stab (ofFnTorUnits L D ξ)⁻¹.1 T) ∧ ∀ I, Stab (co I) T ∧ Stab (optionEquivLeftCoeff I) T := by
  obtain ⟨G, π, powerSeriesEqTeichmuller⟩ := zModIdentity_125 L D hL
  let l := List.ofFn fun (j : Fin n) (τ : Fin n → K) => (torUnits L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).1
  let l' := List.ofFn fun (j : Fin n) (τ : Fin n → K) => (torUnits L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j))⁻¹.1
  obtain ⟨c, hc⟩ := CoeffZeroOneCoeffMemTheory.existsSubringProd (G := G) (A := subalgebraInProof_144 L) l fun f hf => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
    exact (powerSeriesEqTeichmuller _ j).1
  obtain ⟨c', hc'⟩ := CoeffZeroOneCoeffMemTheory.existsSubringProd (G := G) (A := subalgebraInProof_144 L) l'.reverse fun f hf => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hf)
    exact (powerSeriesEqTeichmuller _ j).2
  have val : ∀ ξ, (ofFnTorUnits L D ξ).1 = l.prod fun j => ξ.coeff j ^ p ^ (n - 1 - j) := fun ξ => by
    rw [ofFnTorUnits, ← Units.coeHom_apply, map_list_prod, Pi.list_prod_apply, List.map_ofFn, List.map_ofFn]
    rfl
  have val' : ∀ ξ, (ofFnTorUnits L D ξ)⁻¹.1 = l'.reverse.prod fun j => ξ.coeff j ^ p ^ (n - 1 - j) := fun ξ => by
    rw [ofFnTorUnits, List.prod_inv_reverse, ← Units.coeHom_apply, map_list_prod, Pi.list_prod_apply, List.map_reverse,
      List.map_reverse, List.map_ofFn, List.map_ofFn, List.map_ofFn]
    rfl
  refine ⟨_, _, mvPowerSeriesGt D π hc val, mvPowerSeriesGt D π hc' val', fun φ hφ => ⟨fun ξ => ?_, fun I => ?_⟩,
    fun T hT => ⟨fun ξ => ?_, fun I => ?_⟩⟩
  · exact val ξ ▸ (hc.mem _).1 φ hφ
  · exact ⟨(hc.coeff_mem I).1 φ hφ, (hc'.coeff_mem I).1 φ hφ⟩
  · exact ⟨val ξ ▸ (hc.mem _).2 T hT, val' ξ ▸ (hc'.mem _).2 T hT⟩
  · exact ⟨(hc.coeff_mem I).2 T hT, (hc'.coeff_mem I).2 T hT⟩

end ArithmeticProofFramework.PrimePowerModules
