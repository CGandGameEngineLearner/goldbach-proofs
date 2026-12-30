import Conjectures.Cuts.Refute6855f8a482f6571ad076abe0.Requests

/-
SPDX-License-Identifier: Apache-2.0
-/

/-! At a stage we have used fewer than continuum many points
outside the discrete base. Also a single request has only countably
many points in all of its designated open sets combined. -/

noncomputable section
namespace CylinderSpace

open Set Cardinal

variable {A : Data} {j : Stage} {q : Req}

def used (A : Data) (j : Stage) : Set R :=
  ⋃ i < j, (fun z => (A z).r) '' (A (Sum.inr i)).B 0

def pool (A : Data) (q : Req) : Set X :=
  ⋃ n, ⋃ m, (A (q.2 n m)).B 0

def tests (A : Data) (q : Req) : Set Gate := Sum.inl ⁻¹' pool A q

structure Fresh (A : Data) (j : Stage) (q : Req) (r : R) : Prop where
  bad : r ∈ Bad A (hits q) q.1
  out : ∀ z ∈ pool A q, r ≠ (A z).r
  old : ∀ i < j, ∀ z ∈ (A (Sum.inr i)).B 0, r ≠ (A z).r
  exc : ∀ g ∈ tests A q, r ∉ exceptional g.val

theorem Old.small_used (o : Old A j) {T : Set R} (h : T.Countable) :
    #↥(T ∪ used A j) < 𝔠 :=
  union_small _ (fun _ hi =>
    ((o.laws _ (right_before.mpr hi)).small.image _)) T h

theorem unused {r : R} (h : r ∉ used A j) (i : Stage) (hi : i < j)
    (z : X) (hz : z ∈ (A (Sum.inr i)).B 0) : r ≠ (A z).r :=
  fun e => h (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,⟨z,hz,e.symm⟩⟩⟩)

theorem Old.small_pool (o : Old A j) (h : Live A j q) : (pool A q).Countable :=
  countable_iUnion fun n => countable_iUnion fun m =>
    (o.laws _ (h.earlier n m)).small

theorem Old.small_tests (o : Old A j) (h : Live A j q) : (tests A q).Countable :=
  (o.small_pool h).preimage Sum.inl_injective

theorem allocate (o : Old A j) (h : Live A j q) : ∃ r, Fresh A j q r := by
  let T := (fun z => (A z).r) '' pool A q ∪ ⋃ g ∈ tests A q, exceptional g.val
  have ct : T.Countable :=
    ((o.small_pool h).image _).union ((o.small_tests h).biUnion fun g _ => g.property)
  obtain ⟨r,hr,nr⟩ := avoid_small (big (bad_closed _ _ _) h.many) (o.small_used ct)
  refine ⟨r,hr,?_,unused (fun a => nr (Or.inr a)),?_⟩
  · exact fun z hz e => nr (Or.inl (Or.inl ⟨z,hz,e.symm⟩))
  · intro g hg e
    exact nr (Or.inl (Or.inr (mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨hg,e⟩⟩)))

end CylinderSpace
