module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.SelfSumOfIsEmpty
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.TagKroneckerMap
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.TagCondition

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

theorem tendstoBound_8 (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ) (he : ∀ i, 0 < e i)
    (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i))) :
    ∃ r : CardMonoCondition (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q)), TagMatrixIccData r ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ)) (m : Matrix κ ι ℚ),
        (∀ k i, 0 ≤ (b k).c i) → (∀ k i, 0 ≤ (a k).c i) →
        Tendsto (fun j => (adjoinIdentity 1 (fun k => (hend (n j) j (b k).c).up (-(b k).h))
          (fun i => (hend (n j) j (a i).c).up (a i).h) m).ex F 1) elimDistinct
          (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
            (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hhy : (elimDistinct : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hElimDistinctEqMonoLeft : TendstoIdealMembershipCondition (elimDistinct : Filter ℕ) (PropDecidableFlatTheory.logCard_13 n e) := fun ξ => (PropDecidableFlatTheory.atTopLogCard n e ξ).mono_left hhy
  have pairInProof_27 := fun ξ ζ => (PropDecidableFlatTheory.tendstoGtLogCard F he hn ξ ζ).mono_left hhy
  obtain ⟨r, hr, hshift⟩ := existsDataAtToNNReal F elimDistinct one_pos (PropDecidableFlatTheory.logCard_13 n e) (PropDecidableFlatTheory.logCard_13 n e) hElimDistinctEqMonoLeft hElimDistinctEqMonoLeft
    fun ξ ζ => ⟨_, (pairInProof_27 ξ ζ).eventually_le_const (lt_add_one _)⟩
  refine ⟨r, ⟨hshift, fun b a m ξ finiteIndexInProof β β' θ hθ => ?_, fun b a m ζ ζ' β β' θ hθ => ?_,
    fun ξ ζ => tendsto_nhds_unique (hr.ackMembership F ξ ζ) (pairInProof_27 ξ ζ)⟩,
    fun b a m hb ha => PropDecidableFlatTheory.tendstoGtTag F he hn hhy hr b a m hb ha⟩
  · refine PropDecidableFlatTheory.powBoundInProof_441 F n e hr m hθ (fun _ => PropDecidableFlatTheory.tagInProof_6 θ _) ?_
    rintro (_ | i)
    exacts [rfl, PropDecidableFlatTheory.tagInProof_6 θ _]
  · refine PropDecidableFlatTheory.powBoundInProof_441 F n e hr m hθ ?_ fun _ => PropDecidableFlatTheory.tagInProof_6 θ _
    rintro (_ | k)
    exacts [rfl, PropDecidableFlatTheory.tagInProof_6 θ _]

end ArithmeticProofFramework.FlatRealization
