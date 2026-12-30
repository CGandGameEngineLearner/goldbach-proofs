import Conjectures.Cuts.Refute6855f8a482f6571ad076abe0.Index
import Conjectures.Cuts.Refute6855f8a482f6571ad076abe0.Diagonal

/-
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
namespace CylinderSpace

open Set Cardinal

private theorem enough : Nonempty ((Req × Stage) ↪ Stage) := by
  apply (le_def _ _).mp
  rw [mk_prod,lift_id,lift_id]
  exact (mul_le_mul' card_req stage_card.le).trans
    (continuum_mul_self.trans stage_card.symm).le

private def page : (Req × Stage) ↪ Stage := Classical.choice enough

def register : Stage → Option Req :=
  Function.extend page (fun p => some p.1) (fun _ => none)

theorem later (r : Req) (i : Stage) : ∃ j, i < j ∧ register j = some r := by
  have e : ∃ u, i < page (r,u) := by
    by_contra! h
    let f (u : Stage) : Iic i := ⟨page (r,u), h u⟩
    have hi : Function.Injective f := fun _ _ he =>
      congrArg Prod.snd (page.injective (congrArg Subtype.val he))
    exact (stage_le_lt i).not_ge (stage_card.ge.trans (mk_le_of_injective hi))
  obtain ⟨u,hu⟩ := e
  exact ⟨_,hu,page.injective.extend_apply (fun p => some p.1) (fun _ => none) (r,u)⟩

theorem scheduled (r : Req) :
    ∃ j, register j = some r ∧ ∀ n m, r.2 n m ∈ Before j := by
  let S := ⋃ n, range (r.2 n)
  have h : S.Countable := countable_iUnion fun _ => countable_range _
  obtain ⟨i,hi⟩ := bound_stages (h.preimage Sum.inr_injective)
  obtain ⟨j,ij,hj⟩ := later r i
  refine ⟨j,hj,fun n m => before_mono ij ?_⟩
  intro t eq
  apply hi t
  change Sum.inr t ∈ S
  rw [← eq]
  exact mem_iUnion.mpr ⟨n,mem_range_self m⟩

theorem union_small {j : Stage} (A : Stage → Set R)
    (h : ∀ i < j, (A i).Countable) (S : Set R) (hs : S.Countable) :
    #↥(S ∪ ⋃ i < j, A i) < 𝔠 := by
  apply lt_of_le_of_lt (mk_union_le _ _)
  apply add_lt_of_lt aleph0_le_continuum (count_small hs)
  apply lt_of_le_of_lt (mk_biUnion_le A (Iio j))
  have l : (⨆ i : Iio j, #(A i)) ≤ ℵ₀ := by
    apply ciSup_le'
    intro i
    exact le_aleph0_iff_set_countable.mpr (h _ i.property)
  exact (mul_le_mul' le_rfl l).trans_lt
    (mul_lt_of_lt aleph0_le_continuum (stage_lt j) aleph0_lt_continuum)

end CylinderSpace
