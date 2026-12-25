import Conjectures.TriangleLogSaving.Oa02.Cases
open Finset
namespace WOa02

def boxD := dg S1F ×ˢ (dg S2F ×ˢ dg S3F)
def box1 (f : Bool) := og f S1F ×ˢ (zg S2F ×ˢ zg S3F)
def box2 (f : Bool) := zg S1F ×ˢ (og f S2F ×ˢ zg S3F)
def box3 (f : Bool) := zg S1F ×ˢ (zg S2F ×ˢ og f S3F)
def boxes (f : Bool) := boxD ∪ (box1 f ∪ (box2 f ∪ box3 f))

lemma mem_boxes (f : Bool) (z : Zed) : z ∈ boxes f ↔ z ∈ space0 ∧ cases4 f (pr z.1) (pr z.2.1) (pr z.2.2) := by
  simp only [boxes,boxD,box1,box2,box3,mem_union,mem_product,dg,zg,og,mem_filter,space0,cases4,off]
  constructor
  · rintro (⟨⟨a,u⟩,⟨b,v⟩,⟨c,w⟩⟩ | ⟨⟨a,u⟩,⟨b,v⟩,⟨c,w⟩⟩ | ⟨⟨a,u⟩,⟨b,v⟩,⟨c,w⟩⟩ | ⟨⟨a,u⟩,⟨b,v⟩,⟨c,w⟩⟩)
    · exact ⟨⟨a,b,c⟩,.inl ⟨u,v,w⟩⟩
    · exact ⟨⟨a,b,c⟩,.inr (.inl ⟨u,v,w⟩)⟩
    · exact ⟨⟨a,b,c⟩,.inr (.inr (.inl ⟨u,v,w⟩))⟩
    · exact ⟨⟨a,b,c⟩,.inr (.inr (.inr ⟨u,v,w⟩))⟩
  · rintro ⟨⟨a,b,c⟩, h⟩
    rcases h with (⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩ | ⟨u,v,w⟩)
    · exact .inl ⟨⟨a,u⟩,⟨b,v⟩,⟨c,w⟩⟩
    · exact .inr (.inl ⟨⟨a,u⟩,⟨b,v⟩,⟨c,w⟩⟩)
    · exact .inr (.inr (.inl ⟨⟨a,u⟩,⟨b,v⟩,⟨c,w⟩⟩))
    · exact .inr (.inr (.inr ⟨⟨a,u⟩,⟨b,v⟩,⟨c,w⟩⟩))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
lemma card_boxes (f : Bool) : (boxes f).card = if f then 9200 else 9228 := by
  have hD : Disjoint boxD (box1 f ∪ (box2 f ∪ box3 f)) := by
    apply disjoint_left.mpr; intro z hd h
    simp only [boxD,box1,box2,box3,dg,zg,og,mem_union,mem_product,mem_filter] at hd h
    rcases h with a | b | c
    · exact a.1.2.1 hd.1.2
    · exact b.2.1.2.1 hd.2.1.2
    · exact c.2.2.2.1 hd.2.2.2
  have h1 : Disjoint (box1 f) (box2 f ∪ box3 f) := by
    apply disjoint_left.mpr; intro z hd h
    simp only [box1,box2,box3,zg,og,mem_union,mem_product,mem_filter] at hd h
    exact notDiag hd.1.2.1 (h.elim (fun a => a.1.2) (fun a => a.1.2))
  have h2 : Disjoint (box2 f) (box3 f) := by
    apply disjoint_left.mpr; intro z hd h
    simp only [box2,box3,zg,og,mem_product,mem_filter] at hd h
    exact notDiag hd.2.1.2.1 h.2.1.2
  rw [boxes,card_union_of_disjoint hD,card_union_of_disjoint h1,card_union_of_disjoint h2]
  obtain ⟨a,b,c,d,e,g,h,i,j,k,l,m⟩ := sizes
  cases f <;> simp only [boxD,box1,box2,box3,card_product,a,b,c,d,e,g,h,i,j,k,l,m] <;> rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
lemma count_of (f : Bool) (P : Zed → Prop) [DecidablePred P]
    (hp : ∀ z ∈ space0, P z ↔ possible f (pr z.1) (pr z.2.1) (pr z.2.2)) :
    (space0.filter P).card = if f then 9200 else 9228 := by
  have eq : space0.filter P = boxes f := by
    ext z; rw [mem_filter,mem_boxes]
    apply and_congr_right; intro hz
    have hz1 := hz
    simp only [space0,mem_product] at hz1
    obtain ⟨a,c,d⟩ := hz1
    exact (hp z hz).trans (classify f _ _ _ (okAt checked.1 a c) (okAt checked.2.1 a d) (okAt checked.2.2 c d))
  rw [eq,card_boxes]
end WOa02
