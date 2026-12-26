import Conjectures.TriangleLogSaving.Ot01.Four
import Conjectures.TriangleLogSaving.Ot01.Single
import Conjectures.TriangleLogSaving.Ot01.Good
import Conjectures.TriangleLogSaving.Ot01.Separate
import Conjectures.TriangleLogSaving.Ot01.Candidates

namespace OT01
open Finset
open scoped Classical

lemma free_one {M : Finset (Finset ℕ)} (f : free (B ∪ M))
    {C : Finset ℕ} (hc : C ∈ M) : free (insert C B) := by
  apply eq_empty_of_forall_notMem
  intro F hh
  obtain ⟨h,w⟩ := mem_filter.mp hh
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
  have inc : insert C B ⊆ B ∪ M := by
    intro U hu
    exact (mem_insert.mp hu).elim (fun e => mem_union_right _ (e.symm ▸ hc))
      (mem_union_left _)
  have z : F ∈ quads (B ∪ M) :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans inc,sz⟩,w⟩
  rw [show quads (B ∪ M) = ∅ from f] at z
  exact notMem_empty F z

lemma eligible {X : Family} (e : eleven X) : X ⊆ E := by
  intro C hc
  obtain ⟨b,a⟩ := e.2.1 C hc
  exact mem_filter.mpr ⟨mem_powerset.mpr b.1,b,a,free_one e.2.2.1.1 hc⟩

lemma obey {X : Family} (e : eleven X) : Rules X :=
  fun _ hc => single (eligible e hc)

lemma feasible {n : ℕ} (hn : n ∈ budgets) : eleven (H n) ∧ act (H n) = A n := by
  obtain ⟨v,f⟩ := good hn
  obtain ⟨h,r⟩ := candidates hn v
  exact ⟨⟨cardH hn,v,⟨f,separated hn⟩,r⟩,h⟩

lemma enters {n k : ℕ} (hn : n ∈ budgets) (c : (A n).card = k) :
    A n ∈ profile eleven k := by
  obtain ⟨e,h⟩ := feasible hn
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,c⟩,H n,e,h⟩
  rw [← h]
  exact (filter_subset live _).trans (eligible e)

lemma prof3 : profile eleven 3 = {A 0} := by
  apply Subset.antisymm
  · intro Y hy
    obtain ⟨d,X,e,rfl⟩ := mem_filter.mp hy
    exact mem_singleton.mpr (three_only e (obey e) (mem_powersetCard.mp d).2)
  · exact singleton_subset_iff.mpr (enters (by decide) threeA)

lemma prof4 : profile eleven 4 = (Ico 1 41).image A := by
  apply Subset.antisymm
  · intro Y hy
    obtain ⟨d,X,e,rfl⟩ := mem_filter.mp hy
    exact four_only e (obey e) (mem_powersetCard.mp d).2
  · intro Y hy
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
    exact enters (mem_range.mpr (mem_Ico.mp hn).2) (fourA hn)

theorem result :
    (∀ X, eleven X → (act X).card = 3 ∨ (act X).card = 4) ∧
    profile eleven 3 = {{{12,142},{80,86,90},{83,119,132}}} ∧
    (profile eleven 4).card = 40 := by
  rw [prof3,zeroA,prof4,countA]
  refine ⟨?_,rfl,rfl⟩
  intro X e
  have := min_act e
  have := upper_four e (obey e)
  omega

end OT01
