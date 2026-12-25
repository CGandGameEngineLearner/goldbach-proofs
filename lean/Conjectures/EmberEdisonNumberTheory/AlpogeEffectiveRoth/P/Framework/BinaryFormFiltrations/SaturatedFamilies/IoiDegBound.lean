module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L] {x : L2Filtration L}

theorem stepIocEq {χ : L → ℝ} (h₀ : χ ⊥ = 0) (S : L) : integratedDegree χ (ofLatticeElement S) = χ S := by
  have pos : ∫ a in Ioi (0 : ℝ), χ ((ofLatticeElement S).step a) = ∫ _ in Ioc (0 : ℝ) 1, χ S := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun a ha => ?_).trans (setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_)
    · rw [stepEqBot_3 S (not_le.1 fun h => ha.2 ⟨ha.1, h⟩), h₀]
    · rw [stepEqS S ha.1 ha.2]
  have neg : ∫ a in Iic (0 : ℝ), (χ ((ofLatticeElement S).step a) - χ ⊤) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun a ha => by rw [stepEqTop S ha, sub_self]
  rw [integratedDegree, pos, neg]
  simp

theorem ioiDegIdentity {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (χ : L' → ℝ) (x : L2Filtration L) : integratedDegree χ (mapRankPreserving f hvImpl ht x) = integratedDegree (fun S => χ (f S)) x := by
  simp only [integratedDegree, stepIdentity_2, ht]

theorem rangeStep_6 {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (hx : (range x.step).Finite) : (range (mapRankPreserving f hvImpl ht x).step).Finite :=
  (hx.image f).subset (range_subset_iff.2 fun a => mem_image_of_mem f (mem_range_self a))

variable (hx : (range x.step).Finite)
include hx

theorem integrableOnGtStep_3 (χ : L → ℝ) {s : Set ℝ} (hs : volume s ≠ ∞) :
    IntegrableOn (fun a => χ (x.step a)) s := by
  classical
  have split : (fun a => χ (x.step a)) = fun a => ∑ S ∈ hx.toFinset, (x.step ⁻¹' {S}).indicator (fun _ => χ S) a := by
    funext a
    have hterm (S : L) (hS : S ≠ x.step a) :
        (x.step ⁻¹' {S}).indicator (fun _ => χ S) a = 0 := by
      exact indicator_of_notMem
        (show a ∉ x.step ⁻¹' {S} from fun h => hS (Set.mem_singleton_iff.mp h).symm) _
    rw [Finset.sum_eq_single (x.step a) (fun S _ hS => hterm S hS) (by simp),
      indicator_of_mem (show a ∈ x.step ⁻¹' {x.step a} from rfl)]
  rw [split]
  exact integrable_finsetSum _ fun S _ => (integrableOn_const hs).indicator
    (ordConnected_singleton.preimage_anti x.anti).measurableSet

theorem integrableOnGtStep_4 {χ : L → ℝ} (h₀ : χ ⊥ = 0) : IntegrableOn (fun a => χ (x.step a)) (Ioi 0) := by
  obtain ⟨R, hR⟩ := existsHxStep hx
  refine (integrableOnGtStep_3 hx χ (s := Ioc 0 R) measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero
    measurableSet_Ioi fun a ha => ?_
  rw [hR.high a (not_le.1 fun h => ha.2 ⟨ha.1, h⟩), h₀]

theorem integrableOnGtStep_2 (χ : L → ℝ) : IntegrableOn (fun a => χ (x.step a) - χ ⊤) (Iic 0) := by
  obtain ⟨R, hR⟩ := existsHxStep hx
  refine (integrableOnGtStep_3 hx (fun S => χ S - χ ⊤) (s := Ioc (-(R : ℝ)) 0)
    measure_Ioc_lt_top.ne).of_forall_sdiff_eq_zero measurableSet_Iic fun a ha => ?_
  rw [hR.low a (not_lt.1 fun h => ha.2 ⟨h, ha.1⟩), sub_self]

theorem ioiDegIdentity_2 {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) :
    integratedDegree (fun S => χ S - ψ S) x = integratedDegree χ x - integratedDegree ψ x := by
  simp only [integratedDegree, sub_sub_sub_comm (χ _) (ψ _) (χ ⊤)]
  rw [integral_sub (integrableOnGtStep_4 hx h₀) (integrableOnGtStep_4 hx h₀'),
    integral_sub (integrableOnGtStep_2 hx χ) (integrableOnGtStep_2 hx ψ)]
  ring

theorem ioiDegIdentity_3 {ι : Type*} (s : Finset ι) {χ : ι → L → ℝ} (h₀ : ∀ i, χ i ⊥ = 0) :
    integratedDegree (fun S => ∑ i ∈ s, χ i S) x = ∑ i ∈ s, integratedDegree (χ i) x := by
  simp only [integratedDegree, ← Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [integral_finsetSum _ fun i _ => integrableOnGtStep_4 hx (h₀ i),
    integral_finsetSum _ fun i _ => integrableOnGtStep_2 hx (χ i)]

theorem ioiDegEqStep {χ : L → ℝ} (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) : integratedDegree χ x = ∫ a, χ (x.step a) := by
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) (integrableGtStep_3 hx χ h₀ h₁), compl_Ioi, integratedDegree]
  simp only [h₁, sub_zero]

theorem ioiDegBound_2 {χ ψ : L → ℝ} (h₀ : χ ⊥ = 0) (h₀' : ψ ⊥ = 0) (h₁ : χ ⊤ = ψ ⊤)
    (le : ∀ a, χ (x.step a) ≤ ψ (x.step a)) : integratedDegree χ x ≤ integratedDegree ψ x := by
  rw [← sub_nonneg, ← ioiDegIdentity_2 hx h₀' h₀, ioiDegEqStep hx (by rw [h₀, h₀', sub_zero]) (by rw [h₁, sub_self])]
  exact integral_nonneg fun a => sub_nonneg.2 (le a)

end L2Filtration
end ArithmeticProofFramework
