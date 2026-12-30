-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.MeasureTheory.QuotientMeasures.UnimodularQuotient
import Functoriality.SmallRank.LFunctions.RankinSelberg.DecayStatements
import Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.ArchimedeanGroup
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.L1
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular archimedeanGLMatrixData matrixData_unitriangular_iff isMulRightInvariant_archimedeanGL)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
instance niBorel : BorelSpace (ArchUnipotent K n) := ⟨rfl⟩
theorem NI_eq_glM_N : ArchUnipotent K n = (archimedeanGLMatrixData (RP K) (CP K) n).N := by
  have e : {u : ArchimedeanGL₃ K n | IsArchimedeanUnitriangular u} = ((archimedeanGLMatrixData (RP K) (CP K) n).N : Set (ArchimedeanGL₃ K n)) := Set.ext fun u => matrixData_unitriangular_iff.symm
  rw [ArchUnipotent, e, Subgroup.closure_eq]
theorem mem_archimedeanUnipotent_iff {u : ArchimedeanGL₃ K n} : u ∈ ArchUnipotent K n ↔ IsArchimedeanUnitriangular u := by
  rw [NI_eq_glM_N]; exact matrixData_unitriangular_iff
theorem isClosed_archimedeanUnipotent : IsClosed (ArchUnipotent K n : Set (ArchimedeanGL₃ K n)) := by
  rw [NI_eq_glM_N]; exact (archimedeanGLMatrixData (RP K) (CP K) n).N_closed
instance : LocallyCompactSpace (ArchUnipotent K n) := SymplecticTransfer.locallyCompactSpace_closed_subgroup isClosed_archimedeanUnipotent
theorem right_of_eq {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] {A B : Subgroup H}
    (e : A = B) (h : ∀ ν : Measure B, ν.IsHaarMeasure → ν.IsMulRightInvariant) {mA : MeasurableSpace A} [BorelSpace A]
    (l : Measure A) (hl : l.IsHaarMeasure) : l.IsMulRightInvariant := by
  subst e
  obtain rfl : mA = Subtype.instMeasurableSpace :=
    (@BorelSpace.measurable_eq A _ mA inferInstance).trans
      (@BorelSpace.measurable_eq A _ Subtype.instMeasurableSpace
        (Subtype.borelSpace (fun x : H => x ∈ A))).symm
  exact h l hl
theorem archimedeanUnipotent_haar_isMulRightInvariant (l : Measure (ArchUnipotent K n)) [hl : l.IsHaarMeasure] : l.IsMulRightInvariant :=
  right_of_eq NI_eq_glM_N (fun ν _ => (archimedeanGLMatrixData (RP K) (CP K) n).N_right ν) l hl
theorem setOf_unipotent_mul_eq_saturation (C : Set (ArchimedeanGL₃ K n)) : {g | ∃ u, IsArchimedeanUnitriangular u ∧ ∃ ρ ∈ C, g = u * ρ} = sat (ArchUnipotent K n) C :=
  Set.ext fun g => by simp only [sat, mem_ofPred_eq, mem_archimedeanUnipotent_iff]
theorem sec : Sec := by
  intro K _ _ n
  refine ⟨?_, fun ν hν => ?_⟩
  · let μ : Measure (ArchimedeanGL₃ K n) := Measure.haar
    let l : Measure (ArchUnipotent K n) := Measure.haar
    have := archimedeanUnipotent_haar_isMulRightInvariant l
    obtain ⟨ν, s, q⟩ := sec_gen_ex (N := ArchUnipotent K n) isClosed_archimedeanUnipotent μ l
    exact ⟨ν, s, μ, l, inferInstance, inferInstance, q⟩
  · obtain ⟨s, μ, l, hμ, hl, q⟩ := hν
    have := isMulRightInvariant_archimedeanGL μ
    have := archimedeanUnipotent_haar_isMulRightInvariant l
    obtain ⟨a, b, c⟩ := sec_gen isClosed_archimedeanUnipotent μ l ν q
    refine ⟨fun C hC => ?_, fun O hO ne => ?_, fun F hi hc x => c F (fun u hu => hi u (mem_archimedeanUnipotent_iff.1 hu)) hc x⟩
    · rw [setOf_unipotent_mul_eq_saturation]; exact a C hC
    · rw [setOf_unipotent_mul_eq_saturation]; exact b O hO ne
end RankinSelbergTheory.L1
