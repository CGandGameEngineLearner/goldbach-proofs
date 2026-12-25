import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.CardCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.EvalEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.AtomDepTheory_2
open Arithmetic Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

variable [CardNatAbsCondition]

section chain
variable {ι κ φ : Type} {n s k : ℕ}

private theorem nullIdentity_2 (p : ℕ) [Fact p.Prime] (r : Pt p κ (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι =>
    n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n) (j : ℕ) :
    null p (ResidueGeometry.PrimeFieldClosure p) n k r τ γ U (j + 1) = null p
        (ResidueGeometry.PrimeFieldClosure p) n k r τ γ U j ⊔ DepZMODTheory.submoduleSubfield_20 p n k r τ γ U j :=
  rfl

theorem nullNeSubfield (p : ℕ) [Fact p.Prime] (r : Pt p κ (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι =>
    n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n) (w : Pt p ι (ResidueGeometry.PrimeFieldClosure p)) :
    ∀ (j : ℕ) (F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n), F ∈ null p (ResidueGeometry.PrimeFieldClosure p) n k r τ γ U j →
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ DepZMODTheory.submoduleSubfield_20 p n k r τ γ U i, ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, hNeInProof => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (hNeInProof (by rw [h0, map_zero])).elim
  | j + 1, F, hF, hNeInProof => by
    rw [nullIdentity_2] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases hb0Impl : ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) w b = 0
    · have ha0 : ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact hNeInProof (by rw [map_add, h, hb0Impl, add_zero])
      obtain ⟨i, hi, G, hG, hG0Impl⟩ := nullNeSubfield p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, hG0Impl⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, hb0Impl⟩

theorem subfieldWittVector (p : ℕ) [Fact p.Prime] (y : DepZMODTheory.BGtPrimePrimeSetoidData ι κ φ s → ℤ) (z : ι → ℤ)
    (h : ∀ m, y (.inl m) ≡ z m [ZMOD (p : ℤ) ^ n]) (F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n) :
    ev (ResidueGeometry.PrimeFieldClosure p) (DepZMODTheory.depthInProof_3 ι κ φ n s) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) y)
        (DepZMODTheory.subfieldInProof_20 (κ := κ) (φ := φ) (s :=
        s) p n F) =
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) F := by
  unfold DepZMODTheory.subfieldInProof_20 ev
  rw [MvPolynomial.aeval_rename]
  congr 1
  congr 1
  funext v
  have ht := wittVectorIdentity_5 (p := p) (S := ResidueGeometry.PrimeFieldClosure p) (ι := Unit) (z := fun _ => y (.inl v.1.1))
    (z' := fun _ => z v.1.1) (l := ()) (n := n) (h v.1.1)
  exact DepWittVectorTheory.wittVectorIffCoeff.1 ht v.1.2 v.2

end chain

section constants
private theorem valueNonneg_52 (k s j : ℕ) : 0 ≤ DepZMODTheory.explicitBounds_23 k s j := by
  unfold DepZMODTheory.explicitBounds_23 DepZMODTheory.explicitBounds_28 DepZMODTheory.explicitBounds_16
  split_ifs
  · exact le_rfl
  · positivity

theorem intermediateFieldBound_3 {k s : ℕ} (hθ : 0 < DepZMODTheory.explicitBounds_12 k s) (j : ℕ) : DepZMODTheory.explicitBounds_12 k s ≤
    DepZMODTheory.explicitBounds_36 k s j := by
  unfold DepZMODTheory.explicitBounds_36
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)

theorem intermediateFieldBound_2 (k s j : ℕ) : DepZMODTheory.explicitBounds_12 k s ≤ DepZMODTheory.iocInProof k s j := by
  unfold DepZMODTheory.iocInProof
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => valueNonneg_52 k s i))
  unfold DepZMODTheory.explicitBounds_28; positivity

end constants

section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem rMemSubmoduleDep {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type}
    [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : idealMvPowerSeries K dep} (hR : R ∈ submoduleDep_6 p dep K 1
        (θ * N)) :
    R ∈ submoduleDep p dep K (valuationLtOne_2 T) (μ * N) ∧ R ∈ submoduleDep p dep K 1 (μ * N) := by
  have hMulEqMulLeMulOfNonnegRight_4 : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [depIffSupport]
    intro a ha
    have h1 : asIdealEqP p (valuationLtOne_2 T) a ≤ asIdealEqP p 1 a :=
      supportIdentitySumLeSumLe (fun l => by unfold valuationLtOne_2; split_ifs <;> simp) a
    linarith [(depIffSupport_4.1 hR) a ha]
  · rw [depIffSupport]
    intro a ha
    linarith [(depIffSupport_4.1 hR) a ha]
end count

end ExplicitBounds.AtomDepTheory_2
