import Conjectures.TriangleLogSaving.Ny04.Report
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace XFour
open Finset

def predicted (E : Finset ℕ) : Prop :=
  ∃ p ∈ E, ∃ q ∈ E, p < q ∧ ¬ goodPair p q

instance (E : Finset ℕ) : Decidable (predicted E) := by
  unfold predicted
  infer_instance

def predBad := (I.powersetCard 2).filter predicted
def predChild := predBad.filter fun E => E ⊆ K

namespace Enumerate

private def right (U : Finset ℕ) (p : ℕ) :=
  U.filter fun q => p < q ∧ ¬ goodPair p q

private lemma pairCount (U : Finset ℕ) :
    ((U.powersetCard 2).filter predicted).card = ∑ p ∈ U, (right U p).card := by
  rw [← card_sigma]
  symm
  refine card_bij (fun x _ => ({x.1,x.2} : Finset ℕ)) ?_ ?_ ?_
  · rintro ⟨p,q⟩ h
    obtain ⟨hp,hq⟩ := mem_sigma.mp h
    obtain ⟨hq,lt,bad⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,p,by simp,q,by simp,lt,bad⟩
    · exact insert_subset hp (singleton_subset_iff.mpr hq)
    · simp [lt.ne]
  · rintro ⟨p,q⟩ h ⟨r,s⟩ h' he
    have pq : p < q := (mem_filter.mp (mem_sigma.mp h).2).2.1
    have rs : r < s := (mem_filter.mp (mem_sigma.mp h').2).2.1
    change ({p,q} : Finset ℕ) = {r,s} at he
    have h1 : p ∈ ({r,s} : Finset ℕ) := he ▸ mem_insert_self p {q}
    have h2 : q ∈ ({r,s} : Finset ℕ) := he ▸ (by simp : q ∈ ({p,q} : Finset ℕ))
    simp only [mem_insert,mem_singleton] at h1 h2
    have pr : p = r := by omega
    have qs : q = s := by omega
    subst r s
    rfl
  · intro E hE
    obtain ⟨h,p,hp,q,hq,lt,bad⟩ := mem_filter.mp hE
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
    refine ⟨⟨p,q⟩,mem_sigma.mpr ⟨sub hp,mem_filter.mpr ⟨sub hq,lt,bad⟩⟩,?_⟩
    change ({p,q} : Finset ℕ) = E
    refine eq_of_subset_of_card_le (insert_subset hp (singleton_subset_iff.mpr hq)) ?_
    simp [sz,lt.ne]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
private lemma countI : (∑ p ∈ I, (right I p).card) = 12312 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
private lemma countK : (∑ p ∈ K, (right K p).card) = 9693 := by decide +kernel

end Enumerate

lemma pred_counts : predBad.card = 12312 ∧ predChild.card = 9693 := by
  have kI : K ⊆ I := fun _ h => mem_range.mpr (mem_Ico.mp h).2
  have eq : predChild = (K.powersetCard 2).filter predicted := by
    ext E
    simp only [predChild,predBad,mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩,
      fun h => ⟨⟨⟨h.1.1.trans kI,h.1.2⟩,h.2⟩,h.1.1⟩⟩
  rw [predBad,eq,Enumerate.pairCount,Enumerate.pairCount]
  exact ⟨Enumerate.countI,Enumerate.countK⟩

end XFour
