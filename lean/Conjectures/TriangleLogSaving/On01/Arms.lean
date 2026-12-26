import Conjectures.TriangleLogSaving.On01.Light
import Conjectures.TriangleLogSaving.Of04.Geometry
import Conjectures.TriangleLogSaving.Of04.Limits

namespace ON01
open Finset OA07Frame OF02Frame OF05 OF04
open scoped Classical

def arms : Finset (Finset ℕ) := {{139,141},{141,142},{141,151}}
def joint (H : Finset (Finset ℕ)) : Prop := ∃ i ∈ D, ∀ C ∈ H, i ∈ C

private def armsList : List Edge := [(139,141),(141,142),(141,151)]

private lemma arm_image : arms = armsList.toFinset.image pairSet := by decide +kernel

private theorem diagram : ∀ i ∈ D,
    (allow false (i,141) = true → (rb 105).testBit i = true → i = 139) ∧
    (allow false (141,i) = true → (rb 105).testBit i = true → i = 142 ∨ i = 151) := by
  decide +kernel

private lemma among {p : Pattern} {x : Edge} (hx : x ∈ candidates false)
    (he : special p x = true) : pairSet x ∈ arms := by
  rcases x with ⟨i,hi⟩
  obtain ⟨a,b,h⟩ := in_list.mp hx
  simp only [special,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at he
  rcases he with ⟨⟨⟨_,rfl|rfl⟩,u⟩,v⟩
  · rcases (diagram hi b).2 h v with rfl|rfl <;> decide +kernel
  · have := (diagram i a).1 h u
    subst i
    decide +kernel

private lemma force_special {x y : Edge} {p : Pattern} (hp : p ∈ patterns)
    (mx : miss false p x = true) (my : miss false p y = true)
    (h : test false false x y = true) : special p x = true := by
  by_contra ne
  have hr : risk false false p x = true := by simp [risk,mx,Bool.eq_false_iff.mpr ne]
  exact (test_iff.mp h).1 p hp hr my

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma only_arms (H : Finset (Finset ℕ)) (h : H ∈ solutions false)
    (hc : Common true H) (hj : joint H) : H ∈ arms.powersetCard 2 := by
  obtain ⟨x,hx,y,hy,ne,rfl,p,hp,q,hq,eq,mx,my⟩ := hc
  have hq' : p = q := key_inj hp hq eq
  subst q
  have diff : pairSet x ≠ pairSet y := fun g => ne (edge_inj (basic hx) (basic hy) g)
  obtain ⟨_,hw⟩ := mem_filter.mp h
  obtain ⟨i,_,hi⟩ := hj
  have a := hi _ (mem_insert_self ..)
  have b := hi _ (mem_insert_of_mem (mem_singleton_self _))
  have h1 := necessary hx hy diff hw
  have h2 := necessary hy hx diff.symm (show works false {pairSet y,pairSet x} from (congrArg (works false) (pair_comm (pairSet x) (pairSet y))).mp hw)
  have ax : apart x y = false :=
    Bool.eq_false_iff.mpr fun e => disjoint_left.mp (sep_iff.mp e) a b
  have ay : apart y x = false :=
    Bool.eq_false_iff.mpr fun e => disjoint_left.mp (sep_iff.mp e) b a
  rw [ax] at h1
  rw [ay] at h2
  exact mem_powersetCard.mpr ⟨insert_subset (among hx (force_special hp mx my h1))
    (singleton_subset_iff.mpr (among hy (force_special hp my mx h2))),card_pair diff⟩

private lemma checks : ∀ x ∈ armsList,
    x.1 < 171 ∧ x.2 < 171 ∧ allow false x = true ∧ 141 ∈ pairSet x ∧
    ∀ y ∈ armsList, x ≠ y → test false (apart x y) x y = true ∧
      (patterns.any fun p => miss false p x && miss false p y) = true := by
  decide +kernel

private lemma all_arms (H : Finset (Finset ℕ)) (h : H ∈ arms.powersetCard 2) :
    H ∈ solutions false ∧ Common true H ∧ joint H := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
  obtain ⟨C,E,diff,rfl⟩ := card_eq_two.mp sz
  rw [arm_image] at sub
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (sub (mem_insert_self C {E}))
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (sub (mem_insert_of_mem (mem_singleton_self E)))
  have ne : x ≠ y := fun e => diff (congrArg pairSet e)
  obtain ⟨xl,xr,xa,xi,hxy⟩ := checks x (List.mem_toFinset.mp hx)
  obtain ⟨yl,yr,ya,yi,_⟩ := checks y (List.mem_toFinset.mp hy)
  obtain ⟨ok,common⟩ := hxy y (List.mem_toFinset.mp hy) ne
  have tx : x ∈ candidates false := in_list.mpr ⟨mem_range.mpr xl,mem_range.mpr xr,xa⟩
  have ty : y ∈ candidates false := in_list.mpr ⟨mem_range.mpr yl,mem_range.mpr yr,ya⟩
  obtain ⟨p,hp,both⟩ := List.any_eq_true.mp common
  refine ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset (one tx).1
    (singleton_subset_iff.mpr (one ty).1),card_pair diff⟩,sufficient tx ty diff ok⟩,
    ⟨x,tx,y,ty,ne,rfl,p,hp,p,hp,rfl,Bool.and_eq_true_iff.mp both⟩,141,by decide,?_⟩
  intro U hu
  rcases mem_insert.mp hu with rfl|hu
  · exact xi
  rwa [mem_singleton.mp hu]

theorem arm_classification :
    (((solutions false).filter (Common true)).filter joint) = arms.powersetCard 2 := by
  ext H
  simp only [mem_filter]
  exact ⟨fun ⟨⟨h,c⟩,j⟩ => only_arms _ h c j,fun h =>
    let ⟨u,v,w⟩ := all_arms _ h
    ⟨⟨u,v⟩,w⟩⟩

end ON01
