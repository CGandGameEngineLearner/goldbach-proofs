import Conjectures.TriangleLogSaving.Ox01.Base
namespace OX1
open F Finset
open scoped Classical
noncomputable section

private def front := (p17 ×ˢ p22).filter fun q =>
  ¬ (q.1 = 1856 ∧ (q.2 = 3085 ∨ q.2 = 3095))
private def tails (k : ℕ) :=
  (p23.filter fun i => i ∉ forbidden k) ×ˢ (p25.filter fun i => i ∉ forbidden k)
private def slice (k : ℕ) := stocks.filter (allowed k)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
private lemma facts : stages.card = 8 ∧ front.card = 66 ∧ (p23 ×ˢ p25).card = 200 ∧
    (tails 5).card = 96 ∧ (tails 2).card = 38 ∧ 5 ∈ stages ∧ 2 ∈ stages ∧
    (stages.image couple).card = stages.card ∧ couple 5 = leftPair ∧ couple 2 = rightPair := by
  decide +kernel

private lemma stocksN : stocks.card = 13200 := by
  change (front ×ˢ (p23 ×ˢ p25)).card = _
  rw [card_product,facts.2.1,facts.2.2.1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma rowsN (k : ℕ) (hk : k = 5 ∨ k = 2) :
    (slice k).card = 66 * (tails k).card := by
  have eq : slice k = front ×ˢ tails k := by
    ext q
    simp only [slice,stocks,front,tails,mem_filter,mem_product,allowed,hk,true_and]
    tauto
  rw [eq,card_product,facts.2.1]

def upperSpec := ∀ {H : Cuts}, H ∈ family →
  ∃ k ∈ stages, ∃ q ∈ stocks, act H = couple k ∧ H \ act H = dry q
def lowerSpec := ∀ {k q}, k ∈ stages → q ∈ stocks →
  (couple k ∪ dry q) ∈ family ∧ act (couple k ∪ dry q) = couple k ∧
    (couple k ∪ dry q) \ act (couple k ∪ dry q) = dry q
def optSpec := ∀ {k q}, k ∈ stages → q ∈ stocks → ((couple k ∪ dry q) ∈ best ↔ allowed k q)

private lemma rejoin (H : Cuts) : act H ∪ (H \ act H) = H := by
  ext C
  simp only [mem_union,mem_sdiff]
  have h : C ∈ act H → C ∈ H := fun hh => (mem_filter.mp hh).1
  tauto

private lemma combineEq {H : Cuts} {k : ℕ} {q : State}
    (a : act H = couple k) (b : H \ act H = dry q) : couple k ∪ dry q = H := by
  rw [← a,← b,rejoin]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private lemma bestCount (up : upperSpec) (lo : lowerSpec) (op : optSpec)
    {k : ℕ} (hk : k ∈ stages) :
    (best.filter fun H => act H = couple k).card = (slice k).card := by
  have injC : Set.InjOn couple (↑stages : Set ℕ) :=
    card_image_iff.mp facts.2.2.2.2.2.2.2.1
  symm
  refine card_bij (fun q _ => couple k ∪ dry q) ?_ ?_ ?_
  · intro q hq
    obtain ⟨hs,ha⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(op hk hs).mpr ha,(lo hk hs).2.1⟩
  · intro p hp q hq e
    have sp := (mem_filter.mp hp).1
    have sq := (mem_filter.mp hq).1
    apply dry_inj sp sq
    rw [← (lo hk sp).2.2,← (lo hk sq).2.2,e]
  · intro H hH
    obtain ⟨hb,hc⟩ := mem_filter.mp hH
    obtain ⟨l,hl,q,hq,h1,h2⟩ := up (mem_filter.mp hb).1
    have eq : l = k := injC hl hk (h1.symm.trans hc)
    subst l
    have he := combineEq h1 h2
    exact ⟨q,mem_filter.mpr ⟨hq,(op hk hq).mp (he.symm ▸ hb)⟩,he⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private lemma bestSplit (up : upperSpec) (op : optSpec) :
    best.card = (best.filter fun H => act H = couple 5).card +
      (best.filter fun H => act H = couple 2).card := by
  let L := best.filter fun H => act H = couple 5
  let R := best.filter fun H => act H = couple 2
  have injC : Set.InjOn couple (↑stages : Set ℕ) :=
    card_image_iff.mp facts.2.2.2.2.2.2.2.1
  have eq : best = L ∪ R := by
    ext H
    rw [mem_union]
    constructor
    · intro h
      obtain ⟨k,hk,q,hq,a,b⟩ := up (mem_filter.mp h).1
      have ha := (op hk hq).mp (show couple k ∪ dry q ∈ best by rw [combineEq a b]; exact h)
      rcases ha.1 with rfl|rfl
      · exact .inl (mem_filter.mpr ⟨h,a⟩)
      · exact .inr (mem_filter.mpr ⟨h,a⟩)
    · exact fun h => h.elim (fun hl => (mem_filter.mp hl).1) (fun hr => (mem_filter.mp hr).1)
  have hd : Disjoint L R := by
    refine disjoint_left.mpr ?_
    intro H hl hr
    have he : couple 5 = couple 2 := (mem_filter.mp hl).2.symm.trans (mem_filter.mp hr).2
    exact (by decide : (5 : ℕ) ≠ 2) (injC facts.2.2.2.2.2.1 facts.2.2.2.2.2.2.1 he)
  exact (congrArg Finset.card eq).trans (card_union_of_disjoint hd)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
lemma counts (up : upperSpec) (lo : lowerSpec) (op : optSpec) :
    family.card = 105600 ∧ (family.image act).card = 8 ∧
    (family.image fun H => H \ act H).card = 13200 ∧
    (∀ H ∈ family, ∀ K ∈ family, (act H ∪ (K \ act K)) ∈ family) ∧ best.card = 8844 ∧
    (best.filter fun H => act H = leftPair).card = 6336 ∧
    (best.filter fun H => act H = rightPair).card = 2508 := by
  obtain ⟨h8,_,_,h96,h38,h5,h2,hi,hl,hr⟩ := facts
  have injC : Set.InjOn couple (↑stages : Set ℕ) := card_image_iff.mp hi
  have left : (best.filter fun H => act H = couple 5).card = 6336 := by
    rw [bestCount up lo op h5,rowsN 5 (.inl rfl),h96]
  have right : (best.filter fun H => act H = couple 2).card = 2508 := by
    rw [bestCount up lo op h2,rowsN 2 (.inr rfl),h38]
  refine ⟨?_,?_,?_,?_,?_,hl ▸ left,hr ▸ right⟩
  · have c : (stages ×ˢ stocks).card = 105600 := by rw [card_product,h8,stocksN]
    refine Eq.trans (Eq.symm ?_) c
    refine card_bij (fun p _ => couple p.1 ∪ dry p.2) ?_ ?_ ?_
    · intro p hp
      exact (lo (mem_product.mp hp).1 (mem_product.mp hp).2).1
    · intro p hp q hq e
      obtain ⟨a,b⟩ := mem_product.mp hp
      obtain ⟨c,d⟩ := mem_product.mp hq
      apply Prod.ext
      · apply injC a c
        rw [← (lo a b).2.1,← (lo c d).2.1,e]
      · apply dry_inj b d
        rw [← (lo a b).2.2,← (lo c d).2.2,e]
    · intro H h
      obtain ⟨k,hk,q,hq,a,b⟩ := up h
      exact ⟨(k,q),mem_product.mpr ⟨hk,hq⟩,combineEq a b⟩
  · have eq : family.image act = stages.image couple := by
      ext U
      rw [mem_image,mem_image]
      constructor
      · rintro ⟨H,h,rfl⟩
        obtain ⟨k,hk,_,_,a,_⟩ := up h
        exact ⟨k,hk,a.symm⟩
      · rintro ⟨k,hk,rfl⟩
        obtain ⟨q,hq⟩ := card_pos.mp (show 0 < stocks.card by rw [stocksN]; decide)
        exact ⟨_,(lo hk hq).1,(lo hk hq).2.1⟩
    rw [eq,hi,h8]
  · have eq : (family.image fun H => H \ act H) = stocks.image dry := by
      ext U
      rw [mem_image,mem_image]
      constructor
      · rintro ⟨H,h,rfl⟩
        obtain ⟨_,_,q,hq,_,b⟩ := up h
        exact ⟨q,hq,b.symm⟩
      · rintro ⟨q,hq,rfl⟩
        exact ⟨_,(lo h5 hq).1,(lo h5 hq).2.2⟩
    rw [eq,card_image_of_injOn dry_inj,stocksN]
  · intro H h K g
    obtain ⟨k,hk,_,_,a,_⟩ := up h
    obtain ⟨_,_,q,hq,_,b⟩ := up g
    rw [a,b]
    exact (lo hk hq).1
  · rw [bestSplit up op,left,right]
end
end OX1
