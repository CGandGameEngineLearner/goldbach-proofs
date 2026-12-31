import ResearchSupport.DeltaGln.RatDelta
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.BaseData
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.LocalData
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.LevelConductor
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.SymmetricPowerData
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.Powers

/-!
Adaptation of ClassicalNewforms/Main.lean 21–22 and
ClassicalConverseTheorem/LocalTwists.lean 94–120 in gln 9924a353b78b.
The invariant subspace argument only needs dimension strictly greater than one.
-/
set_option autoImplicit false
noncomputable section
namespace GoldbachGL.Rational
open Complex MeasureTheory Matrix
open Automorphic (IsChar)
open GeneralLinearForms GeneralLinearForms.ClassicalNewforms
open GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Cuspidal
open UpperHalfPlane hiding I
open scoped Classical

theorem allSymmetric (B : DeltaBase) : B.St_sym := by
  have h : B.St_deltaMatch := s_deltaMatch B (s_data B)
  exact s_deltaSym B (s_data B) h

theorem twistedOrth {Z : GaussianFoundations.Flow} {d : ℕ} (hd : 1 < d)
    (ρ : ClassicalNewforms.Rep Z d) (s : ∀ t, ρ (Z.real t) = 1)
    (i : ModelCorollaries.Statement.IsIrreducible fun z => (ρ z).1)
    {χ : Z → ℂ} (h : IsChar 1 χ) :
    ∫ g : Z.ker, χ g * (ρ g).1.trace ∂GaussianFoundations.Zeros.haar Z = 0 := by
  have c (i j : Fin d) : Integrable (fun g : Z.ker => χ g * (ρ g).1 i j)
      (GaussianFoundations.Zeros.haar Z) := by
    have : Continuous fun g : Z.ker => (ρ g).1 := by fun_prop
    exact Continuous.integrable_of_hasCompactSupport
      ((h.continuous.comp continuous_subtype_val).mul (this.matrix_elem i j)) (.of_compactSpace _)
  have z (j : Fin d) :
      (fun i => ∫ g : Z.ker, χ g * (ρ g).1 i j ∂GaussianFoundations.Zeros.haar Z) = 0 := by
    generalize hv : (fun i => ∫ g : Z.ker, χ g * (ρ g).1 i j ∂GaussianFoundations.Zeros.haar Z) = v
    have k (y : Z.ker) : (ρ y).1 *ᵥ v = χ y⁻¹ • v := by
      ext i
      subst hv
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
      rw [← integral_finsetSum _ fun k _ => (c k j).const_mul _,
        ← integral_mul_left_eq_self (fun g : Z.ker => χ y⁻¹ * (χ g * (ρ g).1 i j)) y]
      congr
      ext g
      rw [← mul_assoc, ← h.map_mul]
      simp [Matrix.mul_apply, Finset.mul_sum, mul_left_comm]
    refine (i.2 (.span ℂ {v}) fun g x m => ?_).elim Submodule.span_singleton_eq_bot.1 fun e => ?_
    swap
    · have hdim := finrank_span_le_card (R := ℂ) ({v} : Set (Fin d → ℂ))
      rw [e] at hdim
      exact False.elim ((not_le_of_gt hd) (by simpa using hdim))
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 m
    have := k ⟨g * Z.real (-Z.pos g), Z.mem_ker.2 (by rw [Z.pos_mul, Z.pos_real, add_neg_cancel])⟩
    rw [map_mul, s, mul_one] at this
    rw [mulVec_smul, this]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => c j j]
  exact Finset.sum_eq_zero fun j _ => congrFun (z j) j

structure Pure (B : DeltaBase) (m : ℕ) (φ : B.Z → ℂ) : Prop where
  char : IsChar (m+1) φ
  still : B.Still φ
  orth : ∀ χ : B.Z → ℂ, IsChar 1 χ →
    ∫ g : B.Z.ker, χ g * φ g ∂GaussianFoundations.Zeros.haar B.Z = 0
  data : ∃ (e : ℕ) (ε : ℂ) (β : ℕ → Multiset ℂ), (∀ p : Nat.Primes, β (p : ℕ) = localRoots m p) ∧
    B.Data φ β ((ArchimedeanType.hol 11).shifts e m) (fun _ => 0) ε

theorem pureExists (B : DeltaBase) {m : ℕ} (hm : 1 ≤ m) : ∃ φ, Pure B m φ := by
  have hs := allSymmetric B
  obtain ⟨σ, i, s, ε, D⟩ := Pow.deltaParam hs delta_adelic delta_equation m
  refine ⟨trc σ, isChar_traceCharacter σ, fun t => by rw [trc, trc, s, map_one],
    fun _ c => twistedOrth (d:=m+1) (by omega) σ s (UnitaryCharacterTheory.schur_irr i) c,
    0, ε, fun p => sym m (roots (1 : DirichletCharacter ℂ 1) glnTrace p), ?_, ?_⟩
  · exact fun p => identify_roots (b := glnTrace) (p := (p : ℕ)) rfl (fun z hz => (delta_unit p z hz).le) m
  · exact D

end GoldbachGL.Rational
