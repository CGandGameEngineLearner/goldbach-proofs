import Conjectures.TriangleLogSaving.Ny04.Make
import Conjectures.TriangleLogSaving.Ny04.Forward
import Conjectures.TriangleLogSaving.Ny04.NoHit
import Conjectures.TriangleLogSaving.Ny04.TriInd
import Conjectures.TriangleLogSaving.Ny04.PredCounts
import Conjectures.TriangleLogSaving.Ny04.Exceptional

namespace XFour
open Finset

open scoped Classical in
noncomputable def bad := (I.powersetCard 2).filter fun E => ∃ w v, hit E w v

noncomputable def child := bad.filter fun E => E ⊆ K

def rooted (E : Finset ℕ) : Prop :=
  ∃ x ∈ D, (through x).card = 3 ∧ Disjoint (through x) E ∧
    ∃ w v, hit E w v ∧ ∀ i ∈ (I \ E) \ through x, sc w (r i) = sc v (r i)

open scoped Classical in
noncomputable def hub := child.filter rooted

open scoped Classical

lemma extract {E : Finset ℕ} (he : E ∈ predBad) :
    ∃ p ∈ I, ∃ q ∈ I, p < q ∧ ¬ goodPair p q ∧ E = {p,q} := by
  obtain ⟨h,p,hp,q,hq,pq,bd⟩ := mem_filter.mp he
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
  refine ⟨p,sub hp,q,sub hq,pq,bd,Eq.symm ?_⟩
  apply eq_of_subset_of_card_le (insert_subset hp (singleton_subset_iff.mpr hq))
  simp [sz,pq.ne]

lemma below : predBad ⊆ bad := by
  intro E h
  have he : E ∈ I.powersetCard 2 := (mem_filter.mp h).1
  obtain ⟨p,hp,q,hq,pq,b,rfl⟩ := extract h
  obtain ⟨i,j,k,hw,_⟩ := forward p q hp hq pq b
  obtain ⟨a,v,hit',_⟩ := failureFrom p q i j k hw
  exact mem_filter.mpr ⟨he,a,v,hit'⟩

lemma above
    (upper : ∀ p q : ℕ, p ∈ I → q ∈ I → p < q → goodPair p q →
      ∀ a b : ℕ → ℝ, hit {p,q} a b → False) : bad ⊆ predBad := by
  intro E h
  obtain ⟨he,a,b,h⟩ := mem_filter.mp h
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp he
  refine mem_filter.mpr ⟨he,?_⟩
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp sz
  rcases lt_or_gt_of_ne ne with xy|yx
  · exact ⟨x,by simp,y,by simp,xy,
      fun g => upper x y (sub (by simp)) (sub (by simp)) xy g a b h⟩
  · rw [pair_comm] at h
    exact ⟨y,by simp,x,by simp,yx,
      fun g => upper y x (sub (by simp)) (sub (by simp)) yx g a b h⟩

lemma rooted_of {E : Finset ℕ} (he : E ∈ predBad) (hk : E ⊆ K)
    (ne : E ≠ {31,138}) : rooted E := by
  obtain ⟨p,hp,q,hq,pq,b,rfl⟩ := extract he
  obtain ⟨i,j,k,hw,hu⟩ := forward p q hp hq pq b
  obtain ⟨a,v,ha,eq⟩ := failureFrom p q i j k hw
  have p28 : 28 ≤ p := (mem_Ico.mp (hk (by simp))).1
  obtain ⟨x,hx,row⟩ := hu p28 ne
  refine ⟨x,hx,?_⟩
  rw [row]
  obtain ⟨_,_,hi,hj,hk',hd,_⟩ := hw
  obtain ⟨ij,hjI⟩ := Extension.ordered i hi j hj
  have jk := (Extension.ordered j hjI k (mem_inter.mp hk').2).1
  refine ⟨?_,hd.symm,a,v,ha,eq⟩
  simp [ij.ne,jk.ne,(lt_trans ij jk).ne]

lemma special : ({31,138} : Finset ℕ) ∈ predChild := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩,?_⟩
  · decide +kernel
  · simp
  · exact ⟨31,by simp,138,by simp,by decide,by decide +kernel⟩
  · decide +kernel

lemma solution
    (upper : ∀ p q : ℕ, p ∈ I → q ∈ I → p < q → goodPair p q →
      ∀ a b : ℕ → ℝ, hit {p,q} a b → False) :
    bad.card = 12312 ∧ child.card = 9693 ∧ child \ hub = {{31,138}} := by
  have B := Subset.antisymm (above upper) below
  have C : child = predChild := by unfold child; rw [B]; rfl
  refine ⟨B ▸ ?_,C ▸ ?_,?_⟩
  · exact pred_counts.1
  · exact pred_counts.2
  · ext E
    rw [mem_sdiff,mem_singleton]
    constructor
    · rintro ⟨hc,hn⟩
      by_contra he
      apply hn
      refine mem_filter.mpr ⟨hc,?_⟩
      rw [C] at hc
      obtain ⟨hb,hk⟩ := mem_filter.mp hc
      exact rooted_of hb hk he
    · rintro rfl
      refine ⟨C.symm ▸ special,?_⟩
      intro h
      obtain ⟨x,hx,sz,hd,a,b,hit',eq⟩ := (mem_filter.mp h).2
      exact exceptional x hx sz hd a b hit' eq

end XFour
