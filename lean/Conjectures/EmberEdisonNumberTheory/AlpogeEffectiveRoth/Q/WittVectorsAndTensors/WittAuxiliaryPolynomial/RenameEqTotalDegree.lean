module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.CenterInvariant2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.MvPolynomial2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.AlgebraMapLeMul
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ConstantCoeffEqZero
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.SupportedXMemSupported

@[expose] public section

noncomputable section

set_option maxRecDepth 100000
namespace WittVectorDegrees
open MvPolynomial
open scoped Polynomial ENNReal

namespace LeWeightOfNeZeroExistsRenameEqOfTheory

theorem renameEqTotalDegree {p n D : ℕ} (hp : D < p) {k : Type*} [Field k] {H : MvPolynomial (V n) k}
    (hH : PolynomialCondition (depInProof_15 p) D H) : ∃ H₀ : MvPolynomial (Fin n) k,
      rename (fun i => ((i, 0) : V n)) H₀ = H ∧ H₀.totalDegree ≤ D := by
  have hinj : Function.Injective (fun i : Fin n => ((i, 0) : V n)) := fun a b h => by simpa using h
  obtain ⟨H₀, rfl⟩ := exists_rename_eq_of_vars_subset_range H _ hinj (by
    intro v hvImpl
    obtain ⟨a, ha, hva⟩ := (mem_vars_iff_mem_support v).1 hvImpl
    have h1 := (Finsupp.le_weight_of_ne_zero' (depInProof_15 p) (Finsupp.mem_support_iff.1 hva)).trans (hH a ha)
    refine ⟨v.1, Prod.ext rfl ?_⟩
    by_contra h
    have : p ≤ p ^ v.2 := Nat.le_self_pow (fun h' => h h'.symm) p
    simp only [depInProof_15] at h1
    omega)
  refine ⟨H₀, rfl, Finset.sup_le fun a ha => ?_⟩
  have := hH (a.mapDomain fun i => ((i, 0) : V n))
    (by rw [mem_support_iff, coeff_rename_mapDomain _ hinj]; exact mem_support_iff.1 ha)
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj hinj] at this
  simpa [depInProof_15] using this

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

end LeWeightOfNeZeroExistsRenameEqOfTheory
open LeWeightOfNeZeroExistsRenameEqOfTheory

end WittVectorDegrees
