module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.Term

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory_2
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

def RangeCondition_3 (nd : Fin k ↪ OnePoint K) (N : Finset (OnePoint K)) : Prop := ∀ v, v ∈ N ↔ v ∈ Set.range nd

def cardOnePoint_2 (N : Finset (OnePoint K)) : Fin N.card ↪ OnePoint K := N.equivFin.symm.toEmbedding.trans (.subtype _)

omit [Field K] in
theorem rangeCondition (N : Finset (OnePoint K)) : RangeCondition_3 (cardOnePoint_2 N) N := fun v =>
  ⟨fun h => ⟨N.equivFin ⟨v, h⟩, by simp [cardOnePoint_2]⟩, by rintro ⟨i, rfl⟩; exact (N.equivFin.symm i).2⟩

variable {nd : Fin k ↪ OnePoint K} {N : Finset (OnePoint K)}

section Sets
omit [Field K]
theorem RangeCondition_3.zModIff (h : RangeCondition_3 nd N) (i : Fin k) : nd i ∈ N := (h _).2 ⟨i, rfl⟩

theorem RangeCondition_3.supportEqHeight (h : RangeCondition_3 nd N) (F : OnePoint K → ℝ) : ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  have : N = Finset.univ.map nd := Finset.ext fun v => by simpa using h v
  rw [this, Finset.sum_map]

theorem RangeCondition_3.rangeConditionImage [DecidableEq (OnePoint K)] (h : RangeCondition_3 nd N) (r : OnePoint K ↪ OnePoint K) :
    RangeCondition_3 (nd.trans r) (N.image r) := fun v => by
  simp only [Finset.mem_image, h _, Set.mem_range, exists_exists_eq_and, Function.Embedding.trans_apply]

theorem RangeCondition_3.strictMonoEqValuation {k' : ℕ} {aEqZero_2 : Fin k' ↪ OnePoint K} {N' : Finset (OnePoint K)} (h : RangeCondition_3 nd N)
    (h' : RangeCondition_3 aEqZero_2 N') (sub : N ⊆ N') : ∃ e : Fin k ↪ Fin k', (∀ v, aEqZero_2 (e v) = nd v) ∧
      ∀ w ∉ Set.range e, aEqZero_2 w ∉ N := by
  choose e he using fun v => (h' _).1 (sub (h.zModIff v))
  refine ⟨⟨e, fun v w hvw => nd.injective (by rw [← he, ← he, hvw])⟩, he, fun w hw hN => ?_⟩
  obtain ⟨v, hvImpl⟩ := (h _).1 hN
  exact hw ⟨v, aEqZero_2.injective ((he v).trans hvImpl)⟩
end Sets

variable [Infinite K] (h : RangeCondition_3 nd N) (z : OnePoint K → OneCoordFiltration M) (s : OnePoint K)
include h

theorem RangeCondition_3.rangeConditionSubsetRflGt (R : ℕ) : onePointData N z R s = dualNumber_5 nd (fun v => z (nd v)) R s := by
  obtain ⟨e, he, gEqInl⟩ := h.strictMonoEqValuation (rangeCondition N) subset_rfl
  exact zIdentityOneNeZeroEq (aEqZero_2 := cardOnePoint_2 N) (y' := fun v => z (cardOnePoint_2 N v)) _ _ _ _ e he (fun v => by rw [he])
    fun w hw => (gEqInl w hw ((rangeCondition N).zModIff w)).elim

theorem RangeCondition_3.onePointEmbeddingGt (Λ : Frobenius K) : frobeniusFiber Λ N z s = tendstoFinsetSum Λ nd (fun v => z (nd v)) s := funext fun f => by
  classical
  have := (h.rangeConditionImage (onePoint_14 Λ f)).rangeConditionSubsetRflGt (fun v => Λ.Q f • z (Λ.up f v)) (Λ.down f s) (f * Λ.q ^ f)
  simp only [Function.Embedding.trans_apply, onePoint_14, Function.Embedding.coeFn_mk, Λ.sIdentity_5] at this
  exact congrArg ((Λ.Q f)⁻¹ • ·) this

theorem RangeCondition_3.rangeConditionGt (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] :
    frobeniusLimit p N z s = haveILimUnder_2 p nd (fun v => z (nd v)) s := by
  rw [frobeniusLimit, h.onePointEmbeddingGt, haveILimUnder_2]

end ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory_2
